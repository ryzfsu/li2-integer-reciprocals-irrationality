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
def q11EdgeS003G019082F00U : Rat := ((3640881091965737567181 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082F00LogArgument : Rat := ((13403703927925975693198564197606676488286761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082F00AtanArgument : Rat := ((1213627030655245855727 : Rat) / 128101002725000000000)
theorem q11EdgeS003G019082F00U_exact : q11EdgeS003G019082X + frequencyEdge 0 = q11EdgeS003G019082F00U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 2 + (1 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (3640881091965737567181 : Int) * 1272530280062142845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G019082X + frequencyEdge 0) = N3.frac (3640881091965737567181) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082F00U = N3.frac (3640881091965737567181) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3640881091965737567181 : Int) * 1272530280062142845000 = (3640881091965737567181 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X + frequencyEdge 0) = q11EdgeS003G019082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082F00LogArgument_exact : q11EdgeS003G019082F00U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082F00LogArgument := by
  have hBridge1 : q11EdgeS003G019082F00U = N3.frac (3640881091965737567181) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3640881091965737567181 : Int) * (3640881091965737567181 : Int) * (1619333313675035703899554933184694025000000 : Int) = (13256015125833621576367939197606676488286761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082F00U * q11EdgeS003G019082F00U) = N3.frac (13256015125833621576367939197606676488286761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00U ^ 2) = (q11EdgeS003G019082F00U * q11EdgeS003G019082F00U) := pow_two q11EdgeS003G019082F00U
  have hBridge8 : (q11EdgeS003G019082F00U ^ 2) = N3.frac (13256015125833621576367939197606676488286761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13256015125833621576367939197606676488286761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (13403703927925975693198564197606676488286761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082F00U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (13403703927925975693198564197606676488286761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082F00LogArgument = N3.frac (13403703927925975693198564197606676488286761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13403703927925975693198564197606676488286761 : Int) * 1619333313675035703899554933184694025000000 = (13403703927925975693198564197606676488286761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082F00U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082F00AtanArgument_exact : q11EdgeS003G019082F00U / q11EdgeS003G019082Y = q11EdgeS003G019082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G019082F00U = N3.frac (3640881091965737567181) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3640881091965737567181 : Int) * 254506056012428569 * (128101002725000000000 : Int) = (1213627030655245855727 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082F00U / q11EdgeS003G019082Y) = N3.frac (1213627030655245855727) (128101002725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082F00AtanArgument = N3.frac (1213627030655245855727) (128101002725000000000) := rfl
  have hInt10 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1213627030655245855727 : Int) * 128101002725000000000 = (1213627030655245855727 : Int) * 128101002725000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082F00U / q11EdgeS003G019082Y) = q11EdgeS003G019082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082F00LogK : Int := 3
def q11EdgeS003G019082F00LogDown : Rat := ((568811567373 : Rat) / 549755813888)
def q11EdgeS003G019082F00LogUp : Rat := ((1137623134747 : Rat) / 1099511627776)
def q11EdgeS003G019082F00LogY : Rat := ((19055753485 : Rat) / 1118567381261)
theorem q11EdgeS003G019082F00LogK_exact : logRed q11EdgeS003G019082F00LogArgument = q11EdgeS003G019082F00LogK := by
  have hBridge1 : q11EdgeS003G019082F00LogArgument = N3.frac (13403703927925975693198564197606676488286761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (674278559332130245506538474571449722394841 : Int) * 13403703927925975693198564197606676488286761 + (-5581204374610942127721910059392407646134403 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082F00LogArgument.num = (13403703927925975693198564197606676488286761 : Int) ∧ q11EdgeS003G019082F00LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (674278559332130245506538474571449722394841) (-5581204374610942127721910059392407646134403) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13403703927925975693198564197606676488286761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13403703927925975693198564197606676488286761 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13403703927925975693198564197606676488286761 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1619333313675035703899554933184694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1619333313675035703899554933184694025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1619333313675035703899554933184694025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12954666509400285631196439465477552200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13403703927925975693198564197606676488286761 : Int) * 1 * (12954666509400285631196439465477552200000000 : Int) = (13403703927925975693198564197606676488286761 : Int) * 1619333313675035703899554933184694025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082F00LogArgument / pow2z (3 : Int)) = N3.frac (13403703927925975693198564197606676488286761) (12954666509400285631196439465477552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12954666509400285631196439465477552200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12954666509400285631196439465477552199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13403703927925975693198564197606676488286761 : Int) * 3 ≤ (4 : Int) * 12954666509400285631196439465477552200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11607554253823215445190065269090179335139717 rfl
  have hBridge42 : (q11EdgeS003G019082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12954666509400285631196439465477552200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12954666509400285631196439465477552199999999 rfl
  have hInt45 : (2 : Int) * 12954666509400285631196439465477552200000000 ≤ (13403703927925975693198564197606676488286761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14301778764977355817202813661864925064860283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G019082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G019082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13403703927925975693198564197606676488286761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G019082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G019082F00LogDown_exact : rdn (q11EdgeS003G019082F00LogArgument / pow2z q11EdgeS003G019082F00LogK) = q11EdgeS003G019082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G019082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F00LogArgument = N3.frac (13403703927925975693198564197606676488286761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12954666509400285631196439465477552200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13403703927925975693198564197606676488286761 : Int) * 1 * (12954666509400285631196439465477552200000000 : Int) = (13403703927925975693198564197606676488286761 : Int) * 1619333313675035703899554933184694025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F00LogArgument / pow2z q11EdgeS003G019082F00LogK) = N3.frac (13403703927925975693198564197606676488286761) (12954666509400285631196439465477552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12954666509400285631196439465477552200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1137623134746 : Int) * 12954666509400285631196439465477552200000000 ≤ (13403703927925975693198564197606676488286761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8479901792288577666150607382755243380673536 rfl
  have hInt18 : (13403703927925975693198564197606676488286761 : Int) * 1099511627776 < ((1137623134746 : Int)+1) * 12954666509400285631196439465477552200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4474764717111707965045832082722308819326463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082F00LogArgument / pow2z q11EdgeS003G019082F00LogK)) = N3.frac (1137623134746) 1099511627776 := root129_rdn_cert (1137623134746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082F00LogDown = N3.frac (568811567373) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1137623134746 : Int) * 549755813888 = (568811567373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082F00LogArgument / pow2z q11EdgeS003G019082F00LogK)) = q11EdgeS003G019082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082F00LogUp_exact : rup (q11EdgeS003G019082F00LogArgument / pow2z q11EdgeS003G019082F00LogK) = q11EdgeS003G019082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G019082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G019082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F00LogArgument = N3.frac (13403703927925975693198564197606676488286761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12954666509400285631196439465477552200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13403703927925975693198564197606676488286761 : Int) * 1 * (12954666509400285631196439465477552200000000 : Int) = (13403703927925975693198564197606676488286761 : Int) * 1619333313675035703899554933184694025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F00LogArgument / pow2z q11EdgeS003G019082F00LogK) = N3.frac (13403703927925975693198564197606676488286761) (12954666509400285631196439465477552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12954666509400285631196439465477552200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1137623134747 : Int)-1) * 12954666509400285631196439465477552200000000 < (13403703927925975693198564197606676488286761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8479901792288577666150607382755243380673535 rfl
  have hInt18 : (13403703927925975693198564197606676488286761 : Int) * 1099511627776 ≤ (1137623134747 : Int) * 12954666509400285631196439465477552200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4474764717111707965045832082722308819326464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082F00LogArgument / pow2z q11EdgeS003G019082F00LogK)) = N3.frac (1137623134747) 1099511627776 := root129_rup_cert (1137623134747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082F00LogUp = N3.frac (1137623134747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1137623134747 : Int) * 1099511627776 = (1137623134747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082F00LogArgument / pow2z q11EdgeS003G019082F00LogK)) = q11EdgeS003G019082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082F00LogY_exact : logCoordinate q11EdgeS003G019082F00LogDown = q11EdgeS003G019082F00LogY := by
  have hBridge1 : q11EdgeS003G019082F00LogDown = N3.frac (568811567373) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((568811567373 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (19055753485 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082F00LogDown - (1 : Rat)) = N3.frac (19055753485) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((568811567373 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1118567381261 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082F00LogDown + (1 : Rat)) = N3.frac (1118567381261) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19055753485 : Int) * 549755813888 * (1118567381261 : Int) = (19055753485 : Int) * 549755813888 * (1118567381261 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082F00LogDown - (1 : Rat)) / (q11EdgeS003G019082F00LogDown + (1 : Rat))) = N3.frac (19055753485) (1118567381261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082F00LogDown = ((q11EdgeS003G019082F00LogDown - (1 : Rat)) / (q11EdgeS003G019082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082F00LogDown = N3.frac (19055753485) (1118567381261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt23 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19055753485 : Int) * 1118567381261 = (19055753485 : Int) * 1118567381261 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082F00LogDown = q11EdgeS003G019082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082F00LogH0 : Rat := ((2125185088532749829781660065732924954435889293893247582301760646652855339650764954404786629215473835025904123686714103269468 : Rat) / 2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493)
def q11EdgeS003G019082F00LogH1 : Rat := ((566219495889917194606272128642614941802691588194872694057374935764023450166647591117174062258997671 : Rat) / 1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533)
def q11EdgeS003G019082F00LogH2 : Rat := ((1357676118431472913036929628218549476205865815685283674287737698368764695648 : Rat) / 6786973332940174997263781576499231147885951051550884946342994687156108708865)
def q11EdgeS003G019082F00LogH3 : Rat := ((155017897168586085798298767211665305481406947800159 : Rat) / 1084880335263645165527113558393939498406783928846213)
def q11EdgeS003G019082F00LogH4 : Rat := ((13766390946299934480258356 : Rat) / 123868105655688042061061979)
def q11EdgeS003G019082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082F00LogP1 : Rat := ((363121740881089645225 : Rat) / 1251192986421091333950121)
def q11EdgeS003G019082F00LogP2 : Rat := ((131857398700513210916488345922716365300625 : Rat) / 1565483889269329243184868049630504326705315914641)
def q11EdgeS003G019082F00LogP3 : Rat := ((47880288164182284682308803893012985906331810658529181720765625 : Rat) / 1958722462608997113207440570418248527528413001890587286101874368587621561)
def q11EdgeS003G019082F00LogP4 : Rat := ((17386373592066103002865455849915065140891594712203482441475958224846439546625390625 : Rat) / 2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881)
def q11EdgeS003G019082F00LogP5 : Rat := ((6313370246360047257402560883657368959383466614641067603368050441143119218672293172170262771758291015625 : Rat) / 3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601)
def q11EdgeS003G019082F00LogP6 : Rat := ((2292521994685134177129690674168658004341447441220479977817366381962453617998419242298435380542780161883654967909336181640625 : Rat) / 3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721)
theorem q11EdgeS003G019082F00LogH6_exact : hsum (q11EdgeS003G019082F00LogY ^ 2) 6 0 = q11EdgeS003G019082F00LogH6 := by
  have hBridge1 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt2 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge6 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge8 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082F00LogH5_exact : hsum (q11EdgeS003G019082F00LogY ^ 2) 5 1 = q11EdgeS003G019082F00LogH5 := by
  have hBridge1 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt2 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge6 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge8 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363121740881089645225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1251192986421091333950121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH6)) = q11EdgeS003G019082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 5 0 q11EdgeS003G019082F00LogH6 q11EdgeS003G019082F00LogH5 q11EdgeS003G019082F00LogH6_exact hBridge32
theorem q11EdgeS003G019082F00LogH4_exact : hsum (q11EdgeS003G019082F00LogY ^ 2) 4 2 = q11EdgeS003G019082F00LogH4 := by
  have hBridge1 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt2 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge6 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge8 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F00LogH4 = N3.frac (13766390946299934480258356) (123868105655688042061061979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13763122850632004673451331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363121740881089645225 : Int) * (1 : Int) * (13763122850632004673451331 : Int) = (363121740881089645225 : Int) * 1251192986421091333950121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH5) = N3.frac (363121740881089645225) (13763122850632004673451331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13763122850632004673451331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123868105655688042061061979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13763122850632004673451331 + (363121740881089645225 : Int) * 9) * (123868105655688042061061979 : Int) = (13766390946299934480258356 : Int) * 9 * 13763122850632004673451331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH5)) = N3.frac (13766390946299934480258356) (123868105655688042061061979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123868105655688042061061979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123868105655688042061061979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13766390946299934480258356 : Int) * 123868105655688042061061979 = (13766390946299934480258356 : Int) * 123868105655688042061061979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH5)) = q11EdgeS003G019082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 4 1 q11EdgeS003G019082F00LogH5 q11EdgeS003G019082F00LogH4 q11EdgeS003G019082F00LogH5_exact hBridge32
theorem q11EdgeS003G019082F00LogH3_exact : hsum (q11EdgeS003G019082F00LogY ^ 2) 3 3 = q11EdgeS003G019082F00LogH3 := by
  have hBridge1 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt2 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge6 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge8 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F00LogH3 = N3.frac (155017897168586085798298767211665305481406947800159) (1084880335263645165527113558393939498406783928846213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F00LogH4 = N3.frac (13766390946299934480258356) (123868105655688042061061979) := rfl
  have hInt19 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123868105655688042061061979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154982905037663595075301936913419928343826275549459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363121740881089645225 : Int) * (13766390946299934480258356 : Int) * (154982905037663595075301936913419928343826275549459 : Int) = (4998875846070103285261471177911019654381750100 : Int) * 1251192986421091333950121 * 123868105655688042061061979 := rfl
  have hBridge23 : ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH4) = N3.frac (4998875846070103285261471177911019654381750100) (154982905037663595075301936913419928343826275549459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154982905037663595075301936913419928343826275549459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1084880335263645165527113558393939498406783928846213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154982905037663595075301936913419928343826275549459 + (4998875846070103285261471177911019654381750100 : Int) * 7) * (1084880335263645165527113558393939498406783928846213 : Int) = (155017897168586085798298767211665305481406947800159 : Int) * 7 * 154982905037663595075301936913419928343826275549459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH4)) = N3.frac (155017897168586085798298767211665305481406947800159) (1084880335263645165527113558393939498406783928846213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1084880335263645165527113558393939498406783928846213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1084880335263645165527113558393939498406783928846213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155017897168586085798298767211665305481406947800159 : Int) * 1084880335263645165527113558393939498406783928846213 = (155017897168586085798298767211665305481406947800159 : Int) * 1084880335263645165527113558393939498406783928846213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH4)) = q11EdgeS003G019082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 3 2 q11EdgeS003G019082F00LogH4 q11EdgeS003G019082F00LogH3 q11EdgeS003G019082F00LogH4_exact hBridge32
theorem q11EdgeS003G019082F00LogH2_exact : hsum (q11EdgeS003G019082F00LogY ^ 2) 2 4 = q11EdgeS003G019082F00LogH2 := by
  have hBridge1 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt2 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge6 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge8 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F00LogH2 = N3.frac (1357676118431472913036929628218549476205865815685283674287737698368764695648) (6786973332940174997263781576499231147885951051550884946342994687156108708865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F00LogH3 = N3.frac (155017897168586085798298767211665305481406947800159) (1084880335263645165527113558393939498406783928846213) := rfl
  have hInt19 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1084880335263645165527113558393939498406783928846213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1357394666588034999452756315299846229577190210310176989268598937431221741773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363121740881089645225 : Int) * (155017897168586085798298767211665305481406947800159 : Int) * (1357394666588034999452756315299846229577190210310176989268598937431221741773 : Int) = (56290368687582716834662583740649325735121075021337003827752187508590775 : Int) * 1251192986421091333950121 * 1084880335263645165527113558393939498406783928846213 := rfl
  have hBridge23 : ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH3) = N3.frac (56290368687582716834662583740649325735121075021337003827752187508590775) (1357394666588034999452756315299846229577190210310176989268598937431221741773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1357394666588034999452756315299846229577190210310176989268598937431221741773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6786973332940174997263781576499231147885951051550884946342994687156108708865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1357394666588034999452756315299846229577190210310176989268598937431221741773 + (56290368687582716834662583740649325735121075021337003827752187508590775 : Int) * 5) * (6786973332940174997263781576499231147885951051550884946342994687156108708865 : Int) = (1357676118431472913036929628218549476205865815685283674287737698368764695648 : Int) * 5 * 1357394666588034999452756315299846229577190210310176989268598937431221741773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH3)) = N3.frac (1357676118431472913036929628218549476205865815685283674287737698368764695648) (6786973332940174997263781576499231147885951051550884946342994687156108708865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6786973332940174997263781576499231147885951051550884946342994687156108708865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6786973332940174997263781576499231147885951051550884946342994687156108708865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1357676118431472913036929628218549476205865815685283674287737698368764695648 : Int) * 6786973332940174997263781576499231147885951051550884946342994687156108708865 = (1357676118431472913036929628218549476205865815685283674287737698368764695648 : Int) * 6786973332940174997263781576499231147885951051550884946342994687156108708865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH3)) = q11EdgeS003G019082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 2 3 q11EdgeS003G019082F00LogH3 q11EdgeS003G019082F00LogH2 q11EdgeS003G019082F00LogH3_exact hBridge32
theorem q11EdgeS003G019082F00LogH1_exact : hsum (q11EdgeS003G019082F00LogY ^ 2) 1 5 = q11EdgeS003G019082F00LogH1 := by
  have hBridge1 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt2 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge6 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge8 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F00LogH1 = N3.frac (566219495889917194606272128642614941802691588194872694057374935764023450166647591117174062258997671) (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F00LogH2 = N3.frac (1357676118431472913036929628218549476205865815685283674287737698368764695648) (6786973332940174997263781576499231147885951051550884946342994687156108708865) := rfl
  have hInt19 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6786973332940174997263781576499231147885951051550884946342994687156108708865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363121740881089645225 : Int) * (1357676118431472913036929628218549476205865815685283674287737698368764695648 : Int) * (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 : Int) = (98600343135503376892816024655635677905267099990499078161411681305385652231573026886000284296160 : Int) * 1251192986421091333950121 * 6786973332940174997263781576499231147885951051550884946342994687156108708865 := rfl
  have hBridge23 : ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH2) = N3.frac (98600343135503376892816024655635677905267099990499078161411681305385652231573026886000284296160) (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 + (98600343135503376892816024655635677905267099990499078161411681305385652231573026886000284296160 : Int) * 3) * (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 : Int) = (566219495889917194606272128642614941802691588194872694057374935764023450166647591117174062258997671 : Int) * 3 * 1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH2)) = N3.frac (566219495889917194606272128642614941802691588194872694057374935764023450166647591117174062258997671) (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (566219495889917194606272128642614941802691588194872694057374935764023450166647591117174062258997671 : Int) * 1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 = (566219495889917194606272128642614941802691588194872694057374935764023450166647591117174062258997671 : Int) * 1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH2)) = q11EdgeS003G019082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 1 4 q11EdgeS003G019082F00LogH2 q11EdgeS003G019082F00LogH1 q11EdgeS003G019082F00LogH2_exact hBridge32
theorem q11EdgeS003G019082F00LogH0_exact : hsum (q11EdgeS003G019082F00LogY ^ 2) 0 6 = q11EdgeS003G019082F00LogH0 := by
  have hBridge1 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt2 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge6 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge8 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082F00LogH0 = N3.frac (2125185088532749829781660065732924954435889293893247582301760646652855339650764954404786629215473835025904123686714103269468) (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082F00LogH1 = N3.frac (566219495889917194606272128642614941802691588194872694057374935764023450166647591117174062258997671) (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533) := rfl
  have hInt19 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363121740881089645225 : Int) * (566219495889917194606272128642614941802691588194872694057374935764023450166647591117174062258997671 : Int) * (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 : Int) = (205606609068359714914473636916477769202919266077903185137313826678072872572446949279188782555387320869819860005491270975 : Int) * 1251192986421091333950121 * 1698362686640345073688137937853877918374358963284646584937640572248154193543248054270864185924104533 := rfl
  have hBridge23 : ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH1) = N3.frac (205606609068359714914473636916477769202919266077903185137313826678072872572446949279188782555387320869819860005491270975) (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 + (205606609068359714914473636916477769202919266077903185137313826678072872572446949279188782555387320869819860005491270975 : Int) * 1) * (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 : Int) = (2125185088532749829781660065732924954435889293893247582301760646652855339650764954404786629215473835025904123686714103269468 : Int) * 1 * 2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH1)) = N3.frac (2125185088532749829781660065732924954435889293893247582301760646652855339650764954404786629215473835025904123686714103269468) (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2125185088532749829781660065732924954435889293893247582301760646652855339650764954404786629215473835025904123686714103269468 : Int) * 2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 = (2125185088532749829781660065732924954435889293893247582301760646652855339650764954404786629215473835025904123686714103269468 : Int) * 2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082F00LogY ^ 2) * q11EdgeS003G019082F00LogH1)) = q11EdgeS003G019082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 0 5 q11EdgeS003G019082F00LogH1 q11EdgeS003G019082F00LogH0 q11EdgeS003G019082F00LogH1_exact hBridge32
theorem q11EdgeS003G019082F00LogP0_exact : (q11EdgeS003G019082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082F00LogP0 := by
  have hBridge1 : q11EdgeS003G019082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082F00LogP1_exact : (q11EdgeS003G019082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082F00LogP1 := by
  have hBridge1 : q11EdgeS003G019082F00LogP1 = N3.frac (363121740881089645225) (1251192986421091333950121) := rfl
  have hBridge2 : q11EdgeS003G019082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt4 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge8 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge10 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (363121740881089645225 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1 * 1251192986421091333950121 := rfl
  have hBridge15 : (q11EdgeS003G019082F00LogP0 * (q11EdgeS003G019082F00LogY ^ 2)) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (363121740881089645225 : Int) * 1251192986421091333950121 = (363121740881089645225 : Int) * 1251192986421091333950121 := rfl
  have hBridge19 : (q11EdgeS003G019082F00LogP0 * (q11EdgeS003G019082F00LogY ^ 2)) = q11EdgeS003G019082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 0 q11EdgeS003G019082F00LogP0 q11EdgeS003G019082F00LogP1 q11EdgeS003G019082F00LogP0_exact hBridge19
theorem q11EdgeS003G019082F00LogP2_exact : (q11EdgeS003G019082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082F00LogP2 := by
  have hBridge1 : q11EdgeS003G019082F00LogP2 = N3.frac (131857398700513210916488345922716365300625) (1565483889269329243184868049630504326705315914641) := rfl
  have hBridge2 : q11EdgeS003G019082F00LogP1 = N3.frac (363121740881089645225) (1251192986421091333950121) := rfl
  have hBridge3 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt4 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge8 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge10 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge9.trans hBridge8
  have hInt11 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1565483889269329243184868049630504326705315914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (363121740881089645225 : Int) * (363121740881089645225 : Int) * (1565483889269329243184868049630504326705315914641 : Int) = (131857398700513210916488345922716365300625 : Int) * 1251192986421091333950121 * 1251192986421091333950121 := rfl
  have hBridge15 : (q11EdgeS003G019082F00LogP1 * (q11EdgeS003G019082F00LogY ^ 2)) = N3.frac (131857398700513210916488345922716365300625) (1565483889269329243184868049630504326705315914641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1565483889269329243184868049630504326705315914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1565483889269329243184868049630504326705315914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (131857398700513210916488345922716365300625 : Int) * 1565483889269329243184868049630504326705315914641 = (131857398700513210916488345922716365300625 : Int) * 1565483889269329243184868049630504326705315914641 := rfl
  have hBridge19 : (q11EdgeS003G019082F00LogP1 * (q11EdgeS003G019082F00LogY ^ 2)) = q11EdgeS003G019082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 1 q11EdgeS003G019082F00LogP1 q11EdgeS003G019082F00LogP2 q11EdgeS003G019082F00LogP1_exact hBridge19
theorem q11EdgeS003G019082F00LogP3_exact : (q11EdgeS003G019082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082F00LogP3 := by
  have hBridge1 : q11EdgeS003G019082F00LogP3 = N3.frac (47880288164182284682308803893012985906331810658529181720765625) (1958722462608997113207440570418248527528413001890587286101874368587621561) := rfl
  have hBridge2 : q11EdgeS003G019082F00LogP2 = N3.frac (131857398700513210916488345922716365300625) (1565483889269329243184868049630504326705315914641) := rfl
  have hBridge3 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt4 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge8 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge10 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge9.trans hBridge8
  have hInt11 : (1565483889269329243184868049630504326705315914641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1958722462608997113207440570418248527528413001890587286101874368587621561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131857398700513210916488345922716365300625 : Int) * (363121740881089645225 : Int) * (1958722462608997113207440570418248527528413001890587286101874368587621561 : Int) = (47880288164182284682308803893012985906331810658529181720765625 : Int) * 1565483889269329243184868049630504326705315914641 * 1251192986421091333950121 := rfl
  have hBridge15 : (q11EdgeS003G019082F00LogP2 * (q11EdgeS003G019082F00LogY ^ 2)) = N3.frac (47880288164182284682308803893012985906331810658529181720765625) (1958722462608997113207440570418248527528413001890587286101874368587621561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1958722462608997113207440570418248527528413001890587286101874368587621561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1958722462608997113207440570418248527528413001890587286101874368587621561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47880288164182284682308803893012985906331810658529181720765625 : Int) * 1958722462608997113207440570418248527528413001890587286101874368587621561 = (47880288164182284682308803893012985906331810658529181720765625 : Int) * 1958722462608997113207440570418248527528413001890587286101874368587621561 := rfl
  have hBridge19 : (q11EdgeS003G019082F00LogP2 * (q11EdgeS003G019082F00LogY ^ 2)) = q11EdgeS003G019082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 2 q11EdgeS003G019082F00LogP2 q11EdgeS003G019082F00LogP3 q11EdgeS003G019082F00LogP2_exact hBridge19
theorem q11EdgeS003G019082F00LogP4_exact : (q11EdgeS003G019082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082F00LogP4 := by
  have hBridge1 : q11EdgeS003G019082F00LogP4 = N3.frac (17386373592066103002865455849915065140891594712203482441475958224846439546625390625) (2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881) := rfl
  have hBridge2 : q11EdgeS003G019082F00LogP3 = N3.frac (47880288164182284682308803893012985906331810658529181720765625) (1958722462608997113207440570418248527528413001890587286101874368587621561) := rfl
  have hBridge3 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt4 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge8 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge10 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge9.trans hBridge8
  have hInt11 : (1958722462608997113207440570418248527528413001890587286101874368587621561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47880288164182284682308803893012985906331810658529181720765625 : Int) * (363121740881089645225 : Int) * (2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881 : Int) = (17386373592066103002865455849915065140891594712203482441475958224846439546625390625 : Int) * 1958722462608997113207440570418248527528413001890587286101874368587621561 * 1251192986421091333950121 := rfl
  have hBridge15 : (q11EdgeS003G019082F00LogP3 * (q11EdgeS003G019082F00LogY ^ 2)) = N3.frac (17386373592066103002865455849915065140891594712203482441475958224846439546625390625) (2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17386373592066103002865455849915065140891594712203482441475958224846439546625390625 : Int) * 2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881 = (17386373592066103002865455849915065140891594712203482441475958224846439546625390625 : Int) * 2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881 := rfl
  have hBridge19 : (q11EdgeS003G019082F00LogP3 * (q11EdgeS003G019082F00LogY ^ 2)) = q11EdgeS003G019082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 3 q11EdgeS003G019082F00LogP3 q11EdgeS003G019082F00LogP4 q11EdgeS003G019082F00LogP3_exact hBridge19
theorem q11EdgeS003G019082F00LogP5_exact : (q11EdgeS003G019082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082F00LogP5 := by
  have hBridge1 : q11EdgeS003G019082F00LogP5 = N3.frac (6313370246360047257402560883657368959383466614641067603368050441143119218672293172170262771758291015625) (3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601) := rfl
  have hBridge2 : q11EdgeS003G019082F00LogP4 = N3.frac (17386373592066103002865455849915065140891594712203482441475958224846439546625390625) (2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881) := rfl
  have hBridge3 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt4 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge8 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge10 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge9.trans hBridge8
  have hInt11 : (2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17386373592066103002865455849915065140891594712203482441475958224846439546625390625 : Int) * (363121740881089645225 : Int) * (3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601 : Int) = (6313370246360047257402560883657368959383466614641067603368050441143119218672293172170262771758291015625 : Int) * 2450739807561825503157486201809347645561845545865290887355902701656788158071065013377870398158881 * 1251192986421091333950121 := rfl
  have hBridge15 : (q11EdgeS003G019082F00LogP4 * (q11EdgeS003G019082F00LogY ^ 2)) = N3.frac (6313370246360047257402560883657368959383466614641067603368050441143119218672293172170262771758291015625) (3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6313370246360047257402560883657368959383466614641067603368050441143119218672293172170262771758291015625 : Int) * 3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601 = (6313370246360047257402560883657368959383466614641067603368050441143119218672293172170262771758291015625 : Int) * 3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601 := rfl
  have hBridge19 : (q11EdgeS003G019082F00LogP4 * (q11EdgeS003G019082F00LogY ^ 2)) = q11EdgeS003G019082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 4 q11EdgeS003G019082F00LogP4 q11EdgeS003G019082F00LogP5 q11EdgeS003G019082F00LogP4_exact hBridge19
theorem q11EdgeS003G019082F00LogP6_exact : (q11EdgeS003G019082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082F00LogP6 := by
  have hBridge1 : q11EdgeS003G019082F00LogP6 = N3.frac (2292521994685134177129690674168658004341447441220479977817366381962453617998419242298435380542780161883654967909336181640625) (3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721) := rfl
  have hBridge2 : q11EdgeS003G019082F00LogP5 = N3.frac (6313370246360047257402560883657368959383466614641067603368050441143119218672293172170262771758291015625) (3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601) := rfl
  have hBridge3 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hInt4 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge8 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge10 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge9.trans hBridge8
  have hInt11 : (3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6313370246360047257402560883657368959383466614641067603368050441143119218672293172170262771758291015625 : Int) * (363121740881089645225 : Int) * (3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721 : Int) = (2292521994685134177129690674168658004341447441220479977817366381962453617998419242298435380542780161883654967909336181640625 : Int) * 3066348458764331125637439526834067065897094335681341528306815776083949879910811699069996306541007861046225546647487174601 * 1251192986421091333950121 := rfl
  have hBridge15 : (q11EdgeS003G019082F00LogP5 * (q11EdgeS003G019082F00LogY ^ 2)) = N3.frac (2292521994685134177129690674168658004341447441220479977817366381962453617998419242298435380542780161883654967909336181640625) (3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2292521994685134177129690674168658004341447441220479977817366381962453617998419242298435380542780161883654967909336181640625 : Int) * 3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721 = (2292521994685134177129690674168658004341447441220479977817366381962453617998419242298435380542780161883654967909336181640625 : Int) * 3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721 := rfl
  have hBridge19 : (q11EdgeS003G019082F00LogP5 * (q11EdgeS003G019082F00LogY ^ 2)) = q11EdgeS003G019082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00LogY ^ 2) 5 q11EdgeS003G019082F00LogP5 q11EdgeS003G019082F00LogP6 q11EdgeS003G019082F00LogP5_exact hBridge19
def q11EdgeS003G019082F00LogPositive : QI := ⟨((1161918011947 : Rat) / 549755813888), ((290479502987 : Rat) / 137438953472)⟩
theorem q11EdgeS003G019082F00LogPositive_exact : logPos q11EdgeS003G019082F00LogArgument q11EdgeS003G019082F00LogK = q11EdgeS003G019082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082F00LogArgument q11EdgeS003G019082F00LogK q11EdgeS003G019082F00LogDown q11EdgeS003G019082F00LogUp q11EdgeS003G019082F00LogY q11EdgeS003G019082F00LogH0 q11EdgeS003G019082F00LogP6 q11EdgeS003G019082F00LogPositive
    q11EdgeS003G019082F00LogDown_exact q11EdgeS003G019082F00LogUp_exact q11EdgeS003G019082F00LogY_exact q11EdgeS003G019082F00LogH0_exact q11EdgeS003G019082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F00LogDown = N3.frac (568811567373) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082F00LogUp = N3.frac (1137623134747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082F00LogY = N3.frac (19055753485) (1118567381261) := rfl
  have hBridge7 : q11EdgeS003G019082F00LogH0 = N3.frac (2125185088532749829781660065732924954435889293893247582301760646652855339650764954404786629215473835025904123686714103269468) (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493) := rfl
  have hBridge8 : q11EdgeS003G019082F00LogP6 = N3.frac (2292521994685134177129690674168658004341447441220479977817366381962453617998419242298435380542780161883654967909336181640625) (3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (568811567373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568811567372 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1118567381261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1118567381260 rfl
  have hInt15 : (0 : Int) * 1118567381261 ≤ (19055753485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19055753485 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G019082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19055753485 : Int) * (2125185088532749829781660065732924954435889293893247582301760646652855339650764954404786629215473835025904123686714103269468 : Int) * (2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673 : Int) = (40497003157077981105495025586675513779735163621180441834414599764091001723750922962814878910354168347721187570218973321575814735095980 : Int) * 1118567381261 * 2124979481923681470066745592096008476666686374627169679116623332826177266778192507455507440432918447705034303826708611998493 := rfl
  have hBridge21 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0) = N3.frac (40497003157077981105495025586675513779735163621180441834414599764091001723750922962814878910354168347721187570218973321575814735095980) (2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (40497003157077981105495025586675513779735163621180441834414599764091001723750922962814878910354168347721187570218973321575814735095980 : Int) * (2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673 : Int) = (80994006314155962210990051173351027559470327242360883668829199528182003447501845925629757820708336695442375140437946643151629470191960 : Int) * 1 * 2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0)) = N3.frac (80994006314155962210990051173351027559470327242360883668829199528182003447501845925629757820708336695442375140437946643151629470191960) (2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4291488551784722589519993981600229620368211985853561503486395670995116888900560829936604512488065846997597323960313591499112941624409828575882033002529725181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19055753485 : Int) * (2292521994685134177129690674168658004341447441220479977817366381962453617998419242298435380542780161883654967909336181640625 : Int) * (4291488551784722589519993981600229620368211985853561503486395670995116888900560829936604512488065846997597323960313591499112941624409828575882033002529725181 : Int) = (43685733989660397073531710361261404244002682207981493990666002126602866670324236200919469412825384261403322319275896107334932861328125 : Int) * 1118567381261 * 3836593685529054094236018905511628437187260481849940980644027089725250819272969990268614265114134884470413605877834587387273466645395994952076721 := rfl
  have hBridge31 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) = N3.frac (43685733989660397073531710361261404244002682207981493990666002126602866670324236200919469412825384261403322319275896107334932861328125) (4291488551784722589519993981600229620368211985853561503486395670995116888900560829936604512488065846997597323960313591499112941624409828575882033002529725181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1118567381261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (19055753485 : Int) * (19055753485 : Int) * (1251192986421091333950121 : Int) = (363121740881089645225 : Int) * 1118567381261 * 1118567381261 := rfl
  have hBridge36 : (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) = N3.frac (363121740881089645225) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G019082F00LogY ^ 2) = (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogY) := pow_two q11EdgeS003G019082F00LogY
  have hBridge38 : (q11EdgeS003G019082F00LogY ^ 2) = N3.frac (363121740881089645225) (1251192986421091333950121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1251192986421091333950121 - (363121740881089645225 : Int) * 1) * (1251192986421091333950121 : Int) = (1250829864680210244304896 : Int) * 1 * 1251192986421091333950121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2)) = N3.frac (1250829864680210244304896) (1251192986421091333950121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4291488551784722589519993981600229620368211985853561503486395670995116888900560829936604512488065846997597323960313591499112941624409828575882033002529725181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1251192986421091333950121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4290243074219864441499244215064219004609589411183796981241827328641569690061176546132040229446896391396066462893145290200073687405975624258537157900376211456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1250829864680210244304896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (43685733989660397073531710361261404244002682207981493990666002126602866670324236200919469412825384261403322319275896107334932861328125 : Int) * 1251192986421091333950121 * (4290243074219864441499244215064219004609589411183796981241827328641569690061176546132040229446896391396066462893145290200073687405975624258537157900376211456 : Int) = (43685733989660397073531710361261404244002682207981493990666002126602866670324236200919469412825384261403322319275896107334932861328125 : Int) * 4291488551784722589519993981600229620368211985853561503486395670995116888900560829936604512488065846997597323960313591499112941624409828575882033002529725181 * (1250829864680210244304896 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2))) = N3.frac (43685733989660397073531710361261404244002682207981493990666002126602866670324236200919469412825384261403322319275896107334932861328125) (4290243074219864441499244215064219004609589411183796981241827328641569690061176546132040229446896391396066462893145290200073687405975624258537157900376211456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4290243074219864441499244215064219004609589411183796981241827328641569690061176546132040229446896391396066462893145290200073687405975624258537157900376211456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2145121537109932220749622107532109502304794705591898490620913664320784845030588273066020114723448195698033231446572645100036843702987812129268578950188105728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (43685733989660397073531710361261404244002682207981493990666002126602866670324236200919469412825384261403322319275896107334932861328125 : Int) * (2145121537109932220749622107532109502304794705591898490620913664320784845030588273066020114723448195698033231446572645100036843702987812129268578950188105728 : Int) = (43685733989660397073531710361261404244002682207981493990666002126602866670324236200919469412825384261403322319275896107334932861328125 : Int) * 1 * 4290243074219864441499244215064219004609589411183796981241827328641569690061176546132040229446896391396066462893145290200073687405975624258537157900376211456 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2)))) = N3.frac (43685733989660397073531710361261404244002682207981493990666002126602866670324236200919469412825384261403322319275896107334932861328125) (2145121537109932220749622107532109502304794705591898490620913664320784845030588273066020114723448195698033231446572645100036843702987812129268578950188105728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G019082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G019082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G019082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G019082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1137623134747 : Int) * 549755813888 - (568811567373 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G019082F00LogUp - q11EdgeS003G019082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1137623134746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (568811567373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1137623134746 : Int) = (1 : Int) * 1099511627776 * (568811567373 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G019082F00LogUp - q11EdgeS003G019082F00LogDown) / q11EdgeS003G019082F00LogDown) = N3.frac (1) (1137623134746) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2145121537109932220749622107532109502304794705591898490620913664320784845030588273066020114723448195698033231446572645100036843702987812129268578950188105728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((80994006314155962210990051173351027559470327242360883668829199528182003447501845925629757820708336695442375140437946643151629470191960 : Int) * 2145121537109932220749622107532109502304794705591898490620913664320784845030588273066020114723448195698033231446572645100036843702987812129268578950188105728 - (43685733989660397073531710361261404244002682207981493990666002126602866670324236200919469412825384261403322319275896107334932861328125 : Int) * 2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673) * (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 : Int) = (2412136237091518959744895067760934651443052804344407656075658801877173480507045596684181058254214809935182326883059581543255537634766761412283258105621120355 : Int) * 2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673 * 2145121537109932220749622107532109502304794705591898490620913664320784845030588273066020114723448195698033231446572645100036843702987812129268578950188105728 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2))))) = N3.frac (2412136237091518959744895067760934651443052804344407656075658801877173480507045596684181058254214809935182326883059581543255537634766761412283258105621120355) (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G019082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2412136237091518959744895067760934651443052804344407656075658801877173480507045596684181058254214809935182326883059581543255537634766761412283258105621120355 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024) * (33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000 : Int) = (71341393390799481635994927831590751198743655858625197605579554851832729611144758710596254487061876109112799524551748473901467191989294831375756414335693509132546364922327487 : Int) * 70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2))))) + ((q11EdgeS003G019082F00LogK : Rat) * L2.lo)) = N3.frac (71341393390799481635994927831590751198743655858625197605579554851832729611144758710596254487061876109112799524551748473901467191989294831375756414335693509132546364922327487) (33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2145121537109932220749622107532109502304794705591898490620913664320784845030588273066020114723448195698033231446572645100036843702987812129268578950188105728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((80994006314155962210990051173351027559470327242360883668829199528182003447501845925629757820708336695442375140437946643151629470191960 : Int) * 2145121537109932220749622107532109502304794705591898490620913664320784845030588273066020114723448195698033231446572645100036843702987812129268578950188105728 + (43685733989660397073531710361261404244002682207981493990666002126602866670324236200919469412825384261403322319275896107334932861328125 : Int) * 2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673) * (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 : Int) = (2412136237091518959747778326204252237649905897228250908755762978902900259110429552824536847454456209524443011864306056904508156907838970555367363674468776605 : Int) * 2376932734328728868632870375831547101835913200425103183189783041212307123409453367607438176116950536188997396597613683272070438688439673 * 2145121537109932220749622107532109502304794705591898490620913664320784845030588273066020114723448195698033231446572645100036843702987812129268578950188105728 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2))))) = N3.frac (2412136237091518959747778326204252237649905897228250908755762978902900259110429552824536847454456209524443011864306056904508156907838970555367363674468776605) (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1137623134746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2412136237091518959747778326204252237649905897228250908755762978902900259110429552824536847454456209524443011864306056904508156907838970555367363674468776605 : Int) * 1137623134746 + (1 : Int) * 70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024) * (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 : Int) = (2412136237153744321172441165085954384665852403026156150685640382143894484624134874197497994767894763324148555935507021740566929883355281743940142516702280349 : Int) * 70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 * 1137623134746 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2))))) + ((q11EdgeS003G019082F00LogUp - q11EdgeS003G019082F00LogDown) / q11EdgeS003G019082F00LogDown)) = N3.frac (2412136237153744321172441165085954384665852403026156150685640382143894484624134874197497994767894763324148555935507021740566929883355281743940142516702280349) (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G019082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2412136237153744321172441165085954384665852403026156150685640382143894484624134874197497994767894763324148555935507021740566929883355281743940142516702280349 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024) * (33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000 : Int) = (71341393390829153000607465754211001434814771441724289772164597927451625597076422095167842352973220729065240845166596044116414264095560477450318740737249978761260730555371073 : Int) * 70789010724627763284737529548559613576058225284532650190490150922585899886009413011178663785873790458035096637736897288301215842198597800265863105356207489024 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2))))) + ((q11EdgeS003G019082F00LogUp - q11EdgeS003G019082F00LogDown) / q11EdgeS003G019082F00LogDown)) + ((q11EdgeS003G019082F00LogK : Rat) * L2.hi)) = N3.frac (71341393390829153000607465754211001434814771441724289772164597927451625597076422095167842352973220729065240845166596044116414264095560477450318740737249978761260730555371073) (33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2323836023894 : Int) * 33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000 ≤ (71341393390799481635994927831590751198743655858625197605579554851832729611144758710596254487061876109112799524551748473901467191989294831375756414335693509132546364922327487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14452348347812237145965277458475931348143991821152544325718567925586043748320835550998521734742696692614990480009658264483271288985652657339294683411447435540003037917478912 rfl
  have hInt114 : (71341393390799481635994927831590751198743655858625197605579554851832729611144758710596254487061876109112799524551748473901467191989294831375756414335693509132546364922327487 : Int) * 1099511627776 < ((2323836023894 : Int)+1) * 33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19302482358129803910065725324612568472593000673684572960243608837274206670346677824845796553046548177587596951772538394748494382839087657271121302342664564459996962082521087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2))))) + ((q11EdgeS003G019082F00LogK : Rat) * L2.lo))) = N3.frac (2323836023894) 1099511627776 := root129_rdn_cert (2323836023894 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2323836023896 : Int)-1) * 33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000 < (71341393390829153000607465754211001434814771441724289772164597927451625597076422095167842352973220729065240845166596044116414264095560477450318740737249978761260730555371073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13321528045336970928655142838387997196929222116086694248566175278481397199257381024346748235762295956766560129382371062496890981271240511269653239108973942882988973933723647 rfl
  have hInt118 : (71341393390829153000607465754211001434814771441724289772164597927451625597076422095167842352973220729065240845166596044116414264095560477450318740737249978761260730555371073 : Int) * 1099511627776 ≤ (2323836023896 : Int) * 33754830705942041056031002783088499820736992494837117285962176762860250418667513375844318287789244870202587431782196659231765671824740314610415985754112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20433302660605070127375859944700502623807770378750423037396001484378853219410132351497570052026948913436027302399825596734874690553499803340762746645138057117011026066276352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2))))) + ((q11EdgeS003G019082F00LogUp - q11EdgeS003G019082F00LogDown) / q11EdgeS003G019082F00LogDown)) + ((q11EdgeS003G019082F00LogK : Rat) * L2.hi))) = N3.frac (2323836023896) 1099511627776 := root129_rup_cert (2323836023896 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G019082F00LogPositive.lo = N3.frac (1161918011947) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G019082F00LogPositive.hi = N3.frac (290479502987) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2323836023894 : Int) * 549755813888 = (1161918011947 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2))))) + ((q11EdgeS003G019082F00LogK : Rat) * L2.lo))) = q11EdgeS003G019082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2323836023896 : Int) * 137438953472 = (290479502987 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082F00LogY * q11EdgeS003G019082F00LogP6) / ((1 : Rat) - (q11EdgeS003G019082F00LogY ^ 2))))) + ((q11EdgeS003G019082F00LogUp - q11EdgeS003G019082F00LogDown) / q11EdgeS003G019082F00LogDown)) + ((q11EdgeS003G019082F00LogK : Rat) * L2.hi))) = q11EdgeS003G019082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G019082F00LogValue : QI := ⟨((1161918011947 : Rat) / 549755813888), ((290479502987 : Rat) / 137438953472)⟩
theorem q11EdgeS003G019082F00LogValue_exact : logI q11EdgeS003G019082F00LogArgument = q11EdgeS003G019082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082F00LogArgument q11EdgeS003G019082F00LogK q11EdgeS003G019082F00LogPositive q11EdgeS003G019082F00LogValue q11EdgeS003G019082F00LogK_exact q11EdgeS003G019082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F00LogArgument = N3.frac (13403703927925975693198564197606676488286761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (13403703927925975693198564197606676488286761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13403703927925975693198564197606676488286760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082F00LogPositive.lo = N3.frac (1161918011947) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G019082F00LogPositive.hi = N3.frac (290479502987) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G019082F00LogValue.lo = N3.frac (1161918011947) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G019082F00LogValue.hi = N3.frac (290479502987) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1161918011947 : Int) * 549755813888 = (1161918011947 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G019082F00LogPositive.lo = q11EdgeS003G019082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (290479502987 : Int) * 137438953472 = (290479502987 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G019082F00LogPositive.hi = q11EdgeS003G019082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082F00AtanMagnitude : Rat := ((1213627030655245855727 : Rat) / 128101002725000000000)
def q11EdgeS003G019082F00AtanReduced : Rat := ((128101002725000000000 : Rat) / 1213627030655245855727)
def q11EdgeS003G019082F00AtanRatio : Rat := ((128101002725000000000 : Rat) / 1213627030655245855727)
def q11EdgeS003G019082F00AtanDown : Rat := ((116055870929 : Rat) / 1099511627776)
def q11EdgeS003G019082F00AtanUp : Rat := ((58027935465 : Rat) / 549755813888)
def q11EdgeS003G019082F00AtanIndex : Nat := 0
theorem q11EdgeS003G019082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082F00AtanArgument = q11EdgeS003G019082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082F00AtanArgument = N3.frac (1213627030655245855727) (128101002725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt5 : (0 : Int) * 128101002725000000000 ≤ (1213627030655245855727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1213627030655245855727 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082F00AtanMagnitude = N3.frac (1213627030655245855727) (128101002725000000000) := rfl
  have hInt8 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1213627030655245855727 : Int) * 128101002725000000000 = (1213627030655245855727 : Int) * 128101002725000000000 := rfl
  have hBridge11 : q11EdgeS003G019082F00AtanArgument = q11EdgeS003G019082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082F00AtanMagnitude = q11EdgeS003G019082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G019082F00AtanMagnitude = N3.frac (1213627030655245855727) (128101002725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt5 : (1 : Int) * 128101002725000000000 < (1213627030655245855727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085526027930245855726 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (128101002725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 128101002725000000000 * (1213627030655245855727 : Int) = (128101002725000000000 : Int) * 1 * (1213627030655245855727 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082F00AtanMagnitude) = N3.frac (128101002725000000000) (1213627030655245855727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082F00AtanReduced = N3.frac (128101002725000000000) (1213627030655245855727) := rfl
  have hInt14 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (128101002725000000000 : Int) * 1213627030655245855727 = (128101002725000000000 : Int) * 1213627030655245855727 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082F00AtanMagnitude) = q11EdgeS003G019082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082F00AtanIndex_exact : atIdx q11EdgeS003G019082F00AtanReduced = q11EdgeS003G019082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G019082F00AtanReduced = N3.frac (128101002725000000000) (1213627030655245855727) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1213627030655245855727 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1213627030655245855726 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (128101002725000000000 : Int) * 8 < (1 : Int) * 1213627030655245855727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188819008855245855726 rfl
  have hBridge13 : q11EdgeS003G019082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G019082F00AtanIndex]
theorem q11EdgeS003G019082F00AtanRatio_exact : (q11EdgeS003G019082F00AtanReduced - (q11EdgeS003G019082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082F00AtanReduced * ((q11EdgeS003G019082F00AtanIndex : Rat) / 4)) = q11EdgeS003G019082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G019082F00AtanReduced = N3.frac (128101002725000000000) (1213627030655245855727) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G019082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G019082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G019082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((128101002725000000000 : Int) * 1 - (0 : Int) * 1213627030655245855727) * (1213627030655245855727 : Int) = (128101002725000000000 : Int) * 1213627030655245855727 * 1 := rfl
  have hBridge16 : (q11EdgeS003G019082F00AtanReduced - ((q11EdgeS003G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (128101002725000000000) (1213627030655245855727) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128101002725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1213627030655245855727 * 1 := rfl
  have hBridge22 : (q11EdgeS003G019082F00AtanReduced * ((q11EdgeS003G019082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082F00AtanReduced * ((q11EdgeS003G019082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (128101002725000000000 : Int) * 1 * (1213627030655245855727 : Int) = (128101002725000000000 : Int) * 1213627030655245855727 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082F00AtanReduced - ((q11EdgeS003G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082F00AtanReduced * ((q11EdgeS003G019082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (128101002725000000000) (1213627030655245855727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082F00AtanRatio = N3.frac (128101002725000000000) (1213627030655245855727) := rfl
  have hInt35 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1213627030655245855727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (128101002725000000000 : Int) * 1213627030655245855727 = (128101002725000000000 : Int) * 1213627030655245855727 := rfl
  have hBridge38 : ((q11EdgeS003G019082F00AtanReduced - ((q11EdgeS003G019082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082F00AtanReduced * ((q11EdgeS003G019082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082F00AtanDown_exact : rdn q11EdgeS003G019082F00AtanRatio = q11EdgeS003G019082F00AtanDown := by
  have hBridge1 : q11EdgeS003G019082F00AtanRatio = N3.frac (128101002725000000000) (1213627030655245855727) := rfl
  have hInt2 : 0 < (1213627030655245855727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116055870929 : Int) * 1213627030655245855727 ≤ (128101002725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231822360585132539617 rfl
  have hInt4 : (128101002725000000000 : Int) * 1099511627776 < ((116055870929 : Int)+1) * 1213627030655245855727 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 981804670070113316109 rfl
  have hBridge5 : (rdn q11EdgeS003G019082F00AtanRatio) = N3.frac (116055870929) 1099511627776 := root129_rdn_cert (116055870929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116055870929 : Int) * 1099511627776 = (116055870929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082F00AtanRatio) = q11EdgeS003G019082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082F00AtanUp_exact : rup q11EdgeS003G019082F00AtanRatio = q11EdgeS003G019082F00AtanUp := by
  have hBridge1 : q11EdgeS003G019082F00AtanRatio = N3.frac (128101002725000000000) (1213627030655245855727) := rfl
  have hInt2 : 0 < (1213627030655245855727 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116055870930 : Int)-1) * 1213627030655245855727 < (128101002725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231822360585132539616 rfl
  have hInt4 : (128101002725000000000 : Int) * 1099511627776 ≤ (116055870930 : Int) * 1213627030655245855727 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 981804670070113316110 rfl
  have hBridge5 : (rup q11EdgeS003G019082F00AtanRatio) = N3.frac (116055870930) 1099511627776 := root129_rup_cert (116055870930 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082F00AtanUp = N3.frac (58027935465) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116055870930 : Int) * 549755813888 = (58027935465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082F00AtanRatio) = q11EdgeS003G019082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082F00AtanH0 : Rat := ((8914487388767010496855425161991656283654158047493756904973450337988874181728231504713652121814063458967667431055237763297893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G019082F00AtanH1 : Rat := ((2450703403723735899879590973567922321221789233659903103142906549454699240288419822838277218776878267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G019082F00AtanH2 : Rat := ((1214764649681259382059283973173073279905256367475685630801369153246574176293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G019082F00AtanH3 : Rat := ((143446301674217100915338379068272417306744964784895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G019082F00AtanH4 : Rat := ((13176963329167122555860567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G019082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082F00AtanP1 : Rat := ((13468965177088707323041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G019082F00AtanP2 : Rat := ((181413022941628233018976106475675100329487681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G019082F00AtanP3 : Rat := ((2443445688671185437842558118068852460064048924772972486256496957921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G019082F00AtanP4 : Rat := ((32910684892819731591649006861531143102030808871646528187688133394168543325448331930757761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G019082F00AtanP5 : Rat := ((443272868775528360902695175816276348891809391340383596598632066103698288447238169446484407708225020948944871201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G019082F00AtanP6 : Rat := ((5970426833485803672340071204941371308361169949432065774445619939878606601516914336378011807076907972157777032505056212634727244642241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G019082F00AtanH6_exact : hsum (-q11EdgeS003G019082F00AtanDown ^ 2) 6 0 = q11EdgeS003G019082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge8 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (-13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082F00AtanH5_exact : hsum (-q11EdgeS003G019082F00AtanDown ^ 2) 5 1 = q11EdgeS003G019082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge8 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (-13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13468965177088707323041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH6)) = q11EdgeS003G019082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F00AtanDown ^ 2) 5 0 q11EdgeS003G019082F00AtanH6 q11EdgeS003G019082F00AtanH5 q11EdgeS003G019082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2fb81bb1ca285fd0 : q11EdgeS003G019082F00AtanH4 = N3.frac (13176963329167122555860567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanH4_exact : hsum (-q11EdgeS003G019082F00AtanDown ^ 2) 4 2 = q11EdgeS003G019082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge8 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (-13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F00AtanH4 = N3.frac (13176963329167122555860567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2fb81bb1ca285fd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13468965177088707323041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13468965177088707323041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH5) = N3.frac (-13468965177088707323041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13468965177088707323041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13176963329167122555860567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH5)) = N3.frac (13176963329167122555860567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13176963329167122555860567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13176963329167122555860567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH5)) = q11EdgeS003G019082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F00AtanDown ^ 2) 4 1 q11EdgeS003G019082F00AtanH5 q11EdgeS003G019082F00AtanH4 q11EdgeS003G019082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a27acefcca4f4181 : q11EdgeS003G019082F00AtanH3 = N3.frac (143446301674217100915338379068272417306744964784895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanH3_exact : hsum (-q11EdgeS003G019082F00AtanDown ^ 2) 3 3 = q11EdgeS003G019082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge8 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (-13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F00AtanH3 = N3.frac (143446301674217100915338379068272417306744964784895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a27acefcca4f4181
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F00AtanH4 = N3.frac (13176963329167122555860567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2fb81bb1ca285fd0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13468965177088707323041 : Int) * (13176963329167122555860567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-177480060220326855260917052948514519884622424247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH4) = N3.frac (-177480060220326855260917052948514519884622424247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-177480060220326855260917052948514519884622424247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143446301674217100915338379068272417306744964784895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH4)) = N3.frac (143446301674217100915338379068272417306744964784895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143446301674217100915338379068272417306744964784895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143446301674217100915338379068272417306744964784895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH4)) = q11EdgeS003G019082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F00AtanDown ^ 2) 3 2 q11EdgeS003G019082F00AtanH4 q11EdgeS003G019082F00AtanH3 q11EdgeS003G019082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_15114f6ddb38c584 : q11EdgeS003G019082F00AtanH2 = N3.frac (1214764649681259382059283973173073279905256367475685630801369153246574176293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanH2_exact : hsum (-q11EdgeS003G019082F00AtanDown ^ 2) 2 4 = q11EdgeS003G019082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge8 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (-13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F00AtanH2 = N3.frac (1214764649681259382059283973173073279905256367475685630801369153246574176293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15114f6ddb38c584
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F00AtanH3 = N3.frac (143446301674217100915338379068272417306744964784895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a27acefcca4f4181
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13468965177088707323041 : Int) * (143446301674217100915338379068272417306744964784895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1932073242032191668388238968353850312637994611823661435380788849842265695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH3) = N3.frac (-1932073242032191668388238968353850312637994611823661435380788849842265695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1932073242032191668388238968353850312637994611823661435380788849842265695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214764649681259382059283973173073279905256367475685630801369153246574176293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH3)) = N3.frac (1214764649681259382059283973173073279905256367475685630801369153246574176293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214764649681259382059283973173073279905256367475685630801369153246574176293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214764649681259382059283973173073279905256367475685630801369153246574176293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH3)) = q11EdgeS003G019082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F00AtanDown ^ 2) 2 3 q11EdgeS003G019082F00AtanH3 q11EdgeS003G019082F00AtanH2 q11EdgeS003G019082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_10752a1874e7e911 : q11EdgeS003G019082F00AtanH1 = N3.frac (2450703403723735899879590973567922321221789233659903103142906549454699240288419822838277218776878267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanH1_exact : hsum (-q11EdgeS003G019082F00AtanDown ^ 2) 1 5 = q11EdgeS003G019082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge8 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (-13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F00AtanH1 = N3.frac (2450703403723735899879590973567922321221789233659903103142906549454699240288419822838277218776878267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10752a1874e7e911
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F00AtanH2 = N3.frac (1214764649681259382059283973173073279905256367475685630801369153246574176293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15114f6ddb38c584
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13468965177088707323041 : Int) * (1214764649681259382059283973173073279905256367475685630801369153246574176293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16361622764915245286659097057910371144334489662030846145926507579964542988220012438243991634867013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH2) = N3.frac (-16361622764915245286659097057910371144334489662030846145926507579964542988220012438243991634867013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16361622764915245286659097057910371144334489662030846145926507579964542988220012438243991634867013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2450703403723735899879590973567922321221789233659903103142906549454699240288419822838277218776878267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH2)) = N3.frac (2450703403723735899879590973567922321221789233659903103142906549454699240288419822838277218776878267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2450703403723735899879590973567922321221789233659903103142906549454699240288419822838277218776878267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2450703403723735899879590973567922321221789233659903103142906549454699240288419822838277218776878267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH2)) = q11EdgeS003G019082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F00AtanDown ^ 2) 1 4 q11EdgeS003G019082F00AtanH2 q11EdgeS003G019082F00AtanH1 q11EdgeS003G019082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4551704ceb43b22 : q11EdgeS003G019082F00AtanH0 = N3.frac (8914487388767010496855425161991656283654158047493756904973450337988874181728231504713652121814063458967667431055237763297893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanH0_exact : hsum (-q11EdgeS003G019082F00AtanDown ^ 2) 0 6 = q11EdgeS003G019082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge8 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (-13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082F00AtanH0 = N3.frac (8914487388767010496855425161991656283654158047493756904973450337988874181728231504713652121814063458967667431055237763297893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4551704ceb43b22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082F00AtanH1 = N3.frac (2450703403723735899879590973567922321221789233659903103142906549454699240288419822838277218776878267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10752a1874e7e911
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13468965177088707323041 : Int) * (2450703403723735899879590973567922321221789233659903103142906549454699240288419822838277218776878267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-33008438804127766302334768998779860898272524659502566984784332424469828560123234678069027301614126957737059830332301249947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH1) = N3.frac (-33008438804127766302334768998779860898272524659502566984784332424469828560123234678069027301614126957737059830332301249947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-33008438804127766302334768998779860898272524659502566984784332424469828560123234678069027301614126957737059830332301249947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8914487388767010496855425161991656283654158047493756904973450337988874181728231504713652121814063458967667431055237763297893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH1)) = N3.frac (8914487388767010496855425161991656283654158047493756904973450337988874181728231504713652121814063458967667431055237763297893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8914487388767010496855425161991656283654158047493756904973450337988874181728231504713652121814063458967667431055237763297893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8914487388767010496855425161991656283654158047493756904973450337988874181728231504713652121814063458967667431055237763297893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082F00AtanDown ^ 2)) * q11EdgeS003G019082F00AtanH1)) = q11EdgeS003G019082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082F00AtanDown ^ 2) 0 5 q11EdgeS003G019082F00AtanH1 q11EdgeS003G019082F00AtanH0 q11EdgeS003G019082F00AtanH1_exact hBridge33
theorem q11EdgeS003G019082F00AtanP0_exact : (q11EdgeS003G019082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G019082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_192004feddd6a915 : q11EdgeS003G019082F00AtanP1 = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanP1_exact : (q11EdgeS003G019082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G019082F00AtanP1 = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_192004feddd6a915
  have hBridge2 : q11EdgeS003G019082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge10 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13468965177088707323041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F00AtanP0 * (q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13468965177088707323041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13468965177088707323041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F00AtanP0 * (q11EdgeS003G019082F00AtanDown ^ 2)) = q11EdgeS003G019082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00AtanDown ^ 2) 0 q11EdgeS003G019082F00AtanP0 q11EdgeS003G019082F00AtanP1 q11EdgeS003G019082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_56fda8b06b1f260f : q11EdgeS003G019082F00AtanP2 = N3.frac (181413022941628233018976106475675100329487681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanP2_exact : (q11EdgeS003G019082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G019082F00AtanP2 = N3.frac (181413022941628233018976106475675100329487681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56fda8b06b1f260f
  have hBridge2 : q11EdgeS003G019082F00AtanP1 = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_192004feddd6a915
  have hBridge3 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge10 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13468965177088707323041 : Int) * (13468965177088707323041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (181413022941628233018976106475675100329487681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F00AtanP1 * (q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (181413022941628233018976106475675100329487681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181413022941628233018976106475675100329487681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (181413022941628233018976106475675100329487681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F00AtanP1 * (q11EdgeS003G019082F00AtanDown ^ 2)) = q11EdgeS003G019082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00AtanDown ^ 2) 1 q11EdgeS003G019082F00AtanP1 q11EdgeS003G019082F00AtanP2 q11EdgeS003G019082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7bc41279416320f0 : q11EdgeS003G019082F00AtanP3 = N3.frac (2443445688671185437842558118068852460064048924772972486256496957921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanP3_exact : (q11EdgeS003G019082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G019082F00AtanP3 = N3.frac (2443445688671185437842558118068852460064048924772972486256496957921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bc41279416320f0
  have hBridge2 : q11EdgeS003G019082F00AtanP2 = N3.frac (181413022941628233018976106475675100329487681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56fda8b06b1f260f
  have hBridge3 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge10 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181413022941628233018976106475675100329487681 : Int) * (13468965177088707323041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2443445688671185437842558118068852460064048924772972486256496957921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F00AtanP2 * (q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (2443445688671185437842558118068852460064048924772972486256496957921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2443445688671185437842558118068852460064048924772972486256496957921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2443445688671185437842558118068852460064048924772972486256496957921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F00AtanP2 * (q11EdgeS003G019082F00AtanDown ^ 2)) = q11EdgeS003G019082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00AtanDown ^ 2) 2 q11EdgeS003G019082F00AtanP2 q11EdgeS003G019082F00AtanP3 q11EdgeS003G019082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_49f259914bb6d194 : q11EdgeS003G019082F00AtanP4 = N3.frac (32910684892819731591649006861531143102030808871646528187688133394168543325448331930757761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanP4_exact : (q11EdgeS003G019082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G019082F00AtanP4 = N3.frac (32910684892819731591649006861531143102030808871646528187688133394168543325448331930757761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49f259914bb6d194
  have hBridge2 : q11EdgeS003G019082F00AtanP3 = N3.frac (2443445688671185437842558118068852460064048924772972486256496957921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bc41279416320f0
  have hBridge3 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge10 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2443445688671185437842558118068852460064048924772972486256496957921 : Int) * (13468965177088707323041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32910684892819731591649006861531143102030808871646528187688133394168543325448331930757761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F00AtanP3 * (q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (32910684892819731591649006861531143102030808871646528187688133394168543325448331930757761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32910684892819731591649006861531143102030808871646528187688133394168543325448331930757761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32910684892819731591649006861531143102030808871646528187688133394168543325448331930757761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F00AtanP3 * (q11EdgeS003G019082F00AtanDown ^ 2)) = q11EdgeS003G019082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00AtanDown ^ 2) 3 q11EdgeS003G019082F00AtanP3 q11EdgeS003G019082F00AtanP4 q11EdgeS003G019082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf2e9b8c4c863cbc : q11EdgeS003G019082F00AtanP5 = N3.frac (443272868775528360902695175816276348891809391340383596598632066103698288447238169446484407708225020948944871201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanP5_exact : (q11EdgeS003G019082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G019082F00AtanP5 = N3.frac (443272868775528360902695175816276348891809391340383596598632066103698288447238169446484407708225020948944871201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf2e9b8c4c863cbc
  have hBridge2 : q11EdgeS003G019082F00AtanP4 = N3.frac (32910684892819731591649006861531143102030808871646528187688133394168543325448331930757761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49f259914bb6d194
  have hBridge3 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge10 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32910684892819731591649006861531143102030808871646528187688133394168543325448331930757761 : Int) * (13468965177088707323041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (443272868775528360902695175816276348891809391340383596598632066103698288447238169446484407708225020948944871201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F00AtanP4 * (q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (443272868775528360902695175816276348891809391340383596598632066103698288447238169446484407708225020948944871201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443272868775528360902695175816276348891809391340383596598632066103698288447238169446484407708225020948944871201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (443272868775528360902695175816276348891809391340383596598632066103698288447238169446484407708225020948944871201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F00AtanP4 * (q11EdgeS003G019082F00AtanDown ^ 2)) = q11EdgeS003G019082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00AtanDown ^ 2) 4 q11EdgeS003G019082F00AtanP4 q11EdgeS003G019082F00AtanP5 q11EdgeS003G019082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8422c4b50ad195c2 : q11EdgeS003G019082F00AtanP6 = N3.frac (5970426833485803672340071204941371308361169949432065774445619939878606601516914336378011807076907972157777032505056212634727244642241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanP6_exact : (q11EdgeS003G019082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G019082F00AtanP6 = N3.frac (5970426833485803672340071204941371308361169949432065774445619939878606601516914336378011807076907972157777032505056212634727244642241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8422c4b50ad195c2
  have hBridge2 : q11EdgeS003G019082F00AtanP5 = N3.frac (443272868775528360902695175816276348891809391340383596598632066103698288447238169446484407708225020948944871201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf2e9b8c4c863cbc
  have hBridge3 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (116055870929 : Int) * (116055870929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13468965177088707323041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082F00AtanDown ^ 2) = (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanDown) := pow_two q11EdgeS003G019082F00AtanDown
  have hBridge10 : (q11EdgeS003G019082F00AtanDown ^ 2) = N3.frac (13468965177088707323041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443272868775528360902695175816276348891809391340383596598632066103698288447238169446484407708225020948944871201 : Int) * (13468965177088707323041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5970426833485803672340071204941371308361169949432065774445619939878606601516914336378011807076907972157777032505056212634727244642241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082F00AtanP5 * (q11EdgeS003G019082F00AtanDown ^ 2)) = N3.frac (5970426833485803672340071204941371308361169949432065774445619939878606601516914336378011807076907972157777032505056212634727244642241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5970426833485803672340071204941371308361169949432065774445619939878606601516914336378011807076907972157777032505056212634727244642241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5970426833485803672340071204941371308361169949432065774445619939878606601516914336378011807076907972157777032505056212634727244642241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082F00AtanP5 * (q11EdgeS003G019082F00AtanDown ^ 2)) = q11EdgeS003G019082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082F00AtanDown ^ 2) 5 q11EdgeS003G019082F00AtanP5 q11EdgeS003G019082F00AtanP6 q11EdgeS003G019082F00AtanP5_exact hBridge19
def q11EdgeS003G019082F00AtanSeries : QI := ⟨((16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551 : Rat) / (45045 * 2 ^ 520)), ((16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G019082F00AtanShifted : QI := ⟨((16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551 : Rat) / (45045 * 2 ^ 520)), ((16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G019082F00AtanPositive : QI := ⟨((4322149738154185435826290433667899339118625872126849562287508241778357899538777327859230789481690706147465439128826665468324547398013072113570828022619426491179417265520999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4322149738156959120949884219872135718798815749119596615656217677941586561987108463277261513883456733057096453575848283607139793151558410377944250004472944079223268979863749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G019082F00AtanValue : QI := ⟨((805740549985 : Rat) / 549755813888), ((402870274993 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a81a062a69ff898c : q11EdgeS003G019082F00AtanSeries.lo = N3.frac (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e786acaf1e705ea0 : q11EdgeS003G019082F00AtanSeries.hi = N3.frac (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanSeries_exact : atser q11EdgeS003G019082F00AtanRatio = q11EdgeS003G019082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082F00AtanRatio q11EdgeS003G019082F00AtanDown q11EdgeS003G019082F00AtanUp q11EdgeS003G019082F00AtanH0 q11EdgeS003G019082F00AtanP6 q11EdgeS003G019082F00AtanSeries
    q11EdgeS003G019082F00AtanDown_exact q11EdgeS003G019082F00AtanUp_exact q11EdgeS003G019082F00AtanH0_exact q11EdgeS003G019082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F00AtanDown = N3.frac (116055870929) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082F00AtanUp = N3.frac (58027935465) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G019082F00AtanH0 = N3.frac (8914487388767010496855425161991656283654158047493756904973450337988874181728231504713652121814063458967667431055237763297893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4551704ceb43b22
  have hBridge7 : q11EdgeS003G019082F00AtanP6 = N3.frac (5970426833485803672340071204941371308361169949432065774445619939878606601516914336378011807076907972157777032505056212634727244642241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8422c4b50ad195c2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (116055870929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116055870929 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G019082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (116055870929 : Int) * (8914487388767010496855425161991656283654158047493756904973450337988874181728231504713652121814063458967667431055237763297893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1034578597788942414676241382973522578230698778834102103296901270597428207472672125666479065753459934130966898962743680126706923385652597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanH0) = N3.frac (1034578597788942414676241382973522578230698778834102103296901270597428207472672125666479065753459934130966898962743680126706923385652597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (116055870929 : Int) * (5970426833485803672340071204941371308361169949432065774445619939878606601516914336378011807076907972157777032505056212634727244642241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (692903085978066606150933511155345295575427798166721282372899294271940307674014345833036227635755680393154096907967441353425484127319728277311889 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanP6) = N3.frac (692903085978066606150933511155345295575427798166721282372899294271940307674014345833036227635755680393154096907967441353425484127319728277311889) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (692903085978066606150933511155345295575427798166721282372899294271940307674014345833036227635755680393154096907967441353425484127319728277311889 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (692903085978066606150933511155345295575427798166721282372899294271940307674014345833036227635755680393154096907967441353425484127319728277311889 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanP6) / (13 : Rat)) = N3.frac (692903085978066606150933511155345295575427798166721282372899294271940307674014345833036227635755680393154096907967441353425484127319728277311889) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1034578597788942414676241382973522578230698778834102103296901270597428207472672125666479065753459934130966898962743680126706923385652597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (692903085978066606150933511155345295575427798166721282372899294271940307674014345833036227635755680393154096907967441353425484127319728277311889 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanH0) - ((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanP6) / (13 : Rat))) = N3.frac (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1034578597788942414676241382973522578230698778834102103296901270597428207472672125666479065753459934130966898962743680126706923385652597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (692903085978066606150933511155345295575427798166721282372899294271940307674014345833036227635755680393154096907967441353425484127319728277311889 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16259474130743163747134955760575735605733724122208222289041736677691040682078803564016040344217585911848205384136926180624947306349767207443536679018550208103321 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanH0) + ((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanP6) / (13 : Rat))) = N3.frac (16259474130743163747134955760575735605733724122208222289041736677691040682078803564016040344217585911848205384136926180624947306349767207443536679018550208103321) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58027935465 : Int) * 1099511627776 - (116055870929 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G019082F00AtanUp - q11EdgeS003G019082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16259474130743163747134955760575735605733724122208222289041736677691040682078803564016040344217585911848205384136926180624947306349767207443536679018550208103321 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanH0) + ((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G019082F00AtanUp - q11EdgeS003G019082F00AtanDown)) = N3.frac (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G019082F00AtanSeries.lo = N3.frac (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a81a062a69ff898c
  have hBridge52 : q11EdgeS003G019082F00AtanSeries.hi = N3.frac (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e786acaf1e705ea0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanH0) - ((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanP6) / (13 : Rat))) = q11EdgeS003G019082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanH0) + ((q11EdgeS003G019082F00AtanDown * q11EdgeS003G019082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G019082F00AtanUp - q11EdgeS003G019082F00AtanDown)) = q11EdgeS003G019082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a9e4ad245816d890 : q11EdgeS003G019082F00AtanShifted.lo = N3.frac (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b04ff6393b8c2908 : q11EdgeS003G019082F00AtanShifted.hi = N3.frac (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanShifted_exact : atanS q11EdgeS003G019082F00AtanReduced = q11EdgeS003G019082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082F00AtanReduced q11EdgeS003G019082F00AtanRatio q11EdgeS003G019082F00AtanIndex q11EdgeS003G019082F00AtanSeries q11EdgeS003G019082F00AtanShifted
    q11EdgeS003G019082F00AtanIndex_exact q11EdgeS003G019082F00AtanRatio_exact q11EdgeS003G019082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F00AtanSeries.lo = N3.frac (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a81a062a69ff898c
  have hBridge5 : q11EdgeS003G019082F00AtanSeries.hi = N3.frac (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e786acaf1e705ea0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G019082F00AtanSeries.lo) = N3.frac (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G019082F00AtanSeries.hi) = N3.frac (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G019082F00AtanShifted.lo = N3.frac (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9e4ad245816d890
  have hBridge17 : q11EdgeS003G019082F00AtanShifted.hi = N3.frac (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b04ff6393b8c2908
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G019082F00AtanSeries.lo) = q11EdgeS003G019082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G019082F00AtanSeries.hi) = q11EdgeS003G019082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G019082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_16d07f52a54315ee : q11EdgeS003G019082F00AtanPositive.lo = N3.frac (4322149738154185435826290433667899339118625872126849562287508241778357899538777327859230789481690706147465439128826665468324547398013072113570828022619426491179417265520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b3befc9ee05be33 : q11EdgeS003G019082F00AtanPositive.hi = N3.frac (4322149738156959120949884219872135718798815749119596615656217677941586561987108463277261513883456733057096453575848283607139793151558410377944250004472944079223268979863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082F00AtanPositive_exact : atanP q11EdgeS003G019082F00AtanMagnitude = q11EdgeS003G019082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082F00AtanMagnitude q11EdgeS003G019082F00AtanReduced q11EdgeS003G019082F00AtanShifted q11EdgeS003G019082F00AtanPositive
    q11EdgeS003G019082F00AtanReduced_exact q11EdgeS003G019082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F00AtanMagnitude = N3.frac (1213627030655245855727) (128101002725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt7 : (1 : Int) * 128101002725000000000 < (1213627030655245855727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085526027930245855726 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082F00AtanShifted.lo = N3.frac (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9e4ad245816d890
  have hBridge24 : q11EdgeS003G019082F00AtanShifted.hi = N3.frac (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b04ff6393b8c2908
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16259474130883782910583939630638319652949757298450667892378080303181491407325128433991176686575905100260700379977820584737311067678092661508010219830172049081241 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4322149738154185435826290433667899339118625872126849562287508241778357899538777327859230789481690706147465439128826665468324547398013072113570828022619426491179417265520999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082F00AtanShifted.hi) = N3.frac (4322149738154185435826290433667899339118625872126849562287508241778357899538777327859230789481690706147465439128826665468324547398013072113570828022619426491179417265520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16259474130738361928749127758995109636501417579309884574400441299204196489969499017683859424800962970790689597271801622733375091981187968838534353301588436712551 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4322149738156959120949884219872135718798815749119596615656217677941586561987108463277261513883456733057096453575848283607139793151558410377944250004472944079223268979863749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082F00AtanShifted.lo) = N3.frac (4322149738156959120949884219872135718798815749119596615656217677941586561987108463277261513883456733057096453575848283607139793151558410377944250004472944079223268979863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082F00AtanPositive.lo = N3.frac (4322149738154185435826290433667899339118625872126849562287508241778357899538777327859230789481690706147465439128826665468324547398013072113570828022619426491179417265520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16d07f52a54315ee
  have hBridge46 : q11EdgeS003G019082F00AtanPositive.hi = N3.frac (4322149738156959120949884219872135718798815749119596615656217677941586561987108463277261513883456733057096453575848283607139793151558410377944250004472944079223268979863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b3befc9ee05be33
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4322149738154185435826290433667899339118625872126849562287508241778357899538777327859230789481690706147465439128826665468324547398013072113570828022619426491179417265520999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4322149738154185435826290433667899339118625872126849562287508241778357899538777327859230789481690706147465439128826665468324547398013072113570828022619426491179417265520999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082F00AtanShifted.hi) = q11EdgeS003G019082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4322149738156959120949884219872135718798815749119596615656217677941586561987108463277261513883456733057096453575848283607139793151558410377944250004472944079223268979863749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4322149738156959120949884219872135718798815749119596615656217677941586561987108463277261513883456733057096453575848283607139793151558410377944250004472944079223268979863749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082F00AtanShifted.lo) = q11EdgeS003G019082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082F00AtanValue_exact : atanI q11EdgeS003G019082F00AtanArgument = q11EdgeS003G019082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082F00AtanArgument q11EdgeS003G019082F00AtanMagnitude q11EdgeS003G019082F00AtanPositive q11EdgeS003G019082F00AtanValue
    q11EdgeS003G019082F00AtanMagnitude_exact q11EdgeS003G019082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F00AtanArgument = N3.frac (1213627030655245855727) (128101002725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (128101002725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128101002724999999999 rfl
  have hInt7 : (0 : Int) * 128101002725000000000 ≤ (1213627030655245855727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1213627030655245855727 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082F00AtanPositive.lo = N3.frac (4322149738154185435826290433667899339118625872126849562287508241778357899538777327859230789481690706147465439128826665468324547398013072113570828022619426491179417265520999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16d07f52a54315ee
  have hBridge10 : q11EdgeS003G019082F00AtanPositive.hi = N3.frac (4322149738156959120949884219872135718798815749119596615656217677941586561987108463277261513883456733057096453575848283607139793151558410377944250004472944079223268979863749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b3befc9ee05be33
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1611481099970 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4322149738154185435826290433667899339118625872126849562287508241778357899538777327859230789481690706147465439128826665468324547398013072113570828022619426491179417265520999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2273553324104435429172876140211074125745993243899653637114586219701007444802631730516233125293385420904215795345506889177107721720826313202567583280082335680112748749737951232 rfl
  have hInt13 : (4322149738154185435826290433667899339118625872126849562287508241778357899538777327859230789481690706147465439128826665468324547398013072113570828022619426491179417265520999307 : Int) * 1099511627776 < ((1611481099970 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 675444274549198781522006457660909950485979575380543431730910973816799492378339575978104900883021634273018018385011978795096104701361837399176087225186502719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G019082F00AtanPositive.lo) = N3.frac (1611481099970) 1099511627776 := root129_rdn_cert (1611481099970 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1611481099972 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4322149738156959120949884219872135718798815749119596615656217677941586561987108463277261513883456733057096453575848283607139793151558410377944250004472944079223268979863749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2374254770631480830896867751581832002566544819876713028471795710447012705762908431388103155621593911905893856485226407811010493376397994579924969596354291385878453218101428223 rfl
  have hInt17 : (4322149738156959120949884219872135718798815749119596615656217677941586561987108463277261513883456733057096453575848283607139793151558410377944250004472944079223268979863749749 : Int) * 1099511627776 ≤ (1611481099972 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 574742828022153379798014846290152073665427999403484040373701483070794231418062875106234870554813143271339957245292460161193333045790156021818700908914547014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G019082F00AtanPositive.hi) = N3.frac (1611481099972) 1099511627776 := root129_rup_cert (1611481099972 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082F00AtanValue.lo = N3.frac (805740549985) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G019082F00AtanValue.hi = N3.frac (402870274993) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1611481099970 : Int) * 549755813888 = (805740549985 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082F00AtanPositive.lo) = q11EdgeS003G019082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1611481099972 : Int) * 274877906944 = (402870274993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082F00AtanPositive.hi) = q11EdgeS003G019082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082F00 : EV := ⟨⟨((665218951363 : Rat) / 1099511627776), ((83152368921 : Rat) / 137438953472)⟩, ⟨((1161918011947 : Rat) / 1099511627776), ((290479502987 : Rat) / 274877906944)⟩, ⟨((805740549985 : Rat) / 549755813888), ((402870274993 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G019082F00AtU_exact : edge q11EdgeS003G019082F00U q11EdgeS003G019082Y = q11EdgeS003G019082F00 := by
  refine q11Edge082_exact q11EdgeS003G019082F00U q11EdgeS003G019082Y q11EdgeS003G019082F00LogArgument q11EdgeS003G019082F00AtanArgument q11EdgeS003G019082F00LogValue q11EdgeS003G019082F00AtanValue q11EdgeS003G019082F00
    q11EdgeS003G019082F00LogArgument_exact q11EdgeS003G019082F00AtanArgument_exact q11EdgeS003G019082F00LogValue_exact q11EdgeS003G019082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082F00U = N3.frac (3640881091965737567181) (1272530280062142845000) := rfl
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
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (3640881091965737567181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3640881091965737567181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082F00LogValue.lo = N3.frac (1161918011947) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G019082F00LogValue.hi = N3.frac (290479502987) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1161918011947 : Int) * (1099511627776 : Int) = (1161918011947 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.lo) = N3.frac (1161918011947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (290479502987 : Int) * (274877906944 : Int) = (290479502987 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.hi) = N3.frac (290479502987) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082F00AtanValue.lo = N3.frac (805740549985) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G019082F00AtanValue.hi = N3.frac (402870274993) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1161918011947 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (62406384171 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.lo) - (1 : Rat)) = N3.frac (62406384171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3640881091965737567181 : Int) * (62406384171 : Int) * (1399161839625375837940581662720000 : Int) = (227214224146143800186864407491951 : Int) * 1272530280062142845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.lo) - (1 : Rat))) = N3.frac (227214224146143800186864407491951) (1399161839625375837940581662720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (805740549985 : Int) * (2186190374414649746782158848 : Int) = (967651616149420159773046875 : Int) * 254506056012428569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082F00AtanValue.lo) = N3.frac (967651616149420159773046875) (2186190374414649746782158848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((227214224146143800186864407491951 : Int) * 2186190374414649746782158848 + (967651616149420159773046875 : Int) * 1399161839625375837940581662720000) * (1399161839625375837940581662720000 : Int) = (846511258481772702441614407491951 : Int) * 1399161839625375837940581662720000 * 2186190374414649746782158848 := rfl
  have hBridge57 : ((q11EdgeS003G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F00AtanValue.lo)) = N3.frac (846511258481772702441614407491951) (1399161839625375837940581662720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((290479502987 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (15601596043 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.hi) - (1 : Rat)) = N3.frac (15601596043) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3640881091965737567181 : Int) * (15601596043 : Int) * (349790459906343959485145415680000 : Int) = (56803556037446170319707536264783 : Int) * 1272530280062142845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.hi) - (1 : Rat))) = N3.frac (56803556037446170319707536264783) (349790459906343959485145415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1093095187207324873391079424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (402870274993 : Int) * (1093095187207324873391079424 : Int) = (483825808075310553336796875 : Int) * 254506056012428569 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082F00AtanValue.hi) = N3.frac (483825808075310553336796875) (1093095187207324873391079424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1093095187207324873391079424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((56803556037446170319707536264783 : Int) * 1093095187207324873391079424 + (483825808075310553336796875 : Int) * 349790459906343959485145415680000) * (349790459906343959485145415680000 : Int) = (211627814621545547387482536264783 : Int) * 349790459906343959485145415680000 * 1093095187207324873391079424 := rfl
  have hBridge77 : ((q11EdgeS003G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F00AtanValue.hi)) = N3.frac (211627814621545547387482536264783) (349790459906343959485145415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1399161839625375837940581662720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (665218951363 : Int) * 1399161839625375837940581662720000 ≤ (846511258481772702441614407491951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1285694808030783605943463340670976 rfl
  have hInt80 : (846511258481772702441614407491951 : Int) * 1099511627776 < ((665218951363 : Int)+1) * 1399161839625375837940581662720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113467031594592231997118322049023 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F00AtanValue.lo))) = N3.frac (665218951363) 1099511627776 := root129_rdn_cert (665218951363 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (349790459906343959485145415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((665218951368 : Int)-1) * 349790459906343959485145415680000 < (211627814621545547387482536264783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134332449412701023107588038852607 rfl
  have hInt84 : (211627814621545547387482536264783 : Int) * 1099511627776 ≤ (665218951368 : Int) * 349790459906343959485145415680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215458010493642936377557376827392 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F00AtanValue.hi))) = N3.frac (665218951368) 1099511627776 := root129_rup_cert (665218951368 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082F00.g.lo = N3.frac (665218951363) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (665218951363 : Int) * 1099511627776 = (665218951363 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F00AtanValue.lo))) = q11EdgeS003G019082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082F00.g.hi = N3.frac (83152368921) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (665218951368 : Int) * 137438953472 = (83152368921 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082F00AtanValue.hi))) = q11EdgeS003G019082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082F00.l.lo = N3.frac (1161918011947) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1161918011947 : Int) * 1099511627776 = (1161918011947 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.lo) = q11EdgeS003G019082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082F00.l.hi = N3.frac (290479502987) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (290479502987 : Int) * 274877906944 = (290479502987 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082F00LogValue.hi) = q11EdgeS003G019082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082F00.a.lo = N3.frac (805740549985) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (805740549985 : Int) * 549755813888 = (805740549985 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G019082F00AtanValue.lo = q11EdgeS003G019082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082F00.a.hi = N3.frac (402870274993) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (402870274993 : Int) * 274877906944 = (402870274993 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G019082F00AtanValue.hi = q11EdgeS003G019082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082F00_exact : edge (q11EdgeS003G019082X + frequencyEdge 0) q11EdgeS003G019082Y = q11EdgeS003G019082F00 := by
  rw [q11EdgeS003G019082F00U_exact]
  exact q11EdgeS003G019082F00AtU_exact

end Li2Lean.P0.Q11Data
end
