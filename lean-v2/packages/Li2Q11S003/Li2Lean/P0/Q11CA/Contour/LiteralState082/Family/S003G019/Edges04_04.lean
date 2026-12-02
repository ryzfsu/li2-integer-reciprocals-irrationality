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
def q11EdgeS003G019082P04U : Rat := ((2050218241888059010931 : Rat) / 1272530280062142845000)
def q11EdgeS003G019082P04LogArgument : Rat := ((4351083641462917765209582991637745977486761 : Rat) / 1619333313675035703899554933184694025000000)
def q11EdgeS003G019082P04AtanArgument : Rat := ((2050218241888059010931 : Rat) / 384303008175000000000)
theorem q11EdgeS003G019082P04U_exact : q11EdgeS003G019082X - pinnedEdge 4 = q11EdgeS003G019082P04U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 32 - (24 : Int) * 1272530280062142845000) * (1272530280062142845000 : Int) = (2050218241888059010931 : Int) * 1272530280062142845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G019082X - pinnedEdge 4) = N3.frac (2050218241888059010931) (1272530280062142845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082P04U = N3.frac (2050218241888059010931) (1272530280062142845000) := rfl
  have hInt9 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2050218241888059010931 : Int) * 1272530280062142845000 = (2050218241888059010931 : Int) * 1272530280062142845000 := rfl
  have hBridge12 : (q11EdgeS003G019082X - pinnedEdge 4) = q11EdgeS003G019082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082P04LogArgument_exact : q11EdgeS003G019082P04U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082P04LogArgument := by
  have hBridge1 : q11EdgeS003G019082P04U = N3.frac (2050218241888059010931) (1272530280062142845000) := rfl
  have hInt2 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2050218241888059010931 : Int) * (2050218241888059010931 : Int) * (1619333313675035703899554933184694025000000 : Int) = (4203394839370563648378957991637745977486761 : Int) * 1272530280062142845000 * 1272530280062142845000 := rfl
  have hBridge6 : (q11EdgeS003G019082P04U * q11EdgeS003G019082P04U) = N3.frac (4203394839370563648378957991637745977486761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04U ^ 2) = (q11EdgeS003G019082P04U * q11EdgeS003G019082P04U) := pow_two q11EdgeS003G019082P04U
  have hBridge8 : (q11EdgeS003G019082P04U ^ 2) = N3.frac (4203394839370563648378957991637745977486761) (1619333313675035703899554933184694025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4203394839370563648378957991637745977486761 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 1619333313675035703899554933184694025000000) * (1619333313675035703899554933184694025000000 : Int) = (4351083641462917765209582991637745977486761 : Int) * 1619333313675035703899554933184694025000000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082P04U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (4351083641462917765209582991637745977486761) (1619333313675035703899554933184694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082P04LogArgument = N3.frac (4351083641462917765209582991637745977486761) (1619333313675035703899554933184694025000000) := rfl
  have hInt23 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4351083641462917765209582991637745977486761 : Int) * 1619333313675035703899554933184694025000000 = (4351083641462917765209582991637745977486761 : Int) * 1619333313675035703899554933184694025000000 := rfl
  have hBridge26 : ((q11EdgeS003G019082P04U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082P04AtanArgument_exact : q11EdgeS003G019082P04U / q11EdgeS003G019082Y = q11EdgeS003G019082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G019082P04U = N3.frac (2050218241888059010931) (1272530280062142845000) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2050218241888059010931 : Int) * 254506056012428569 * (384303008175000000000 : Int) = (2050218241888059010931 : Int) * 1272530280062142845000 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082P04U / q11EdgeS003G019082Y) = N3.frac (2050218241888059010931) (384303008175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082P04AtanArgument = N3.frac (2050218241888059010931) (384303008175000000000) := rfl
  have hInt10 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2050218241888059010931 : Int) * 384303008175000000000 = (2050218241888059010931 : Int) * 384303008175000000000 := rfl
  have hBridge13 : (q11EdgeS003G019082P04U / q11EdgeS003G019082Y) = q11EdgeS003G019082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082P04LogK : Int := 2
def q11EdgeS003G019082P04LogDown : Rat := ((369292953527 : Rat) / 549755813888)
def q11EdgeS003G019082P04LogUp : Rat := ((738585907055 : Rat) / 1099511627776)
def q11EdgeS003G019082P04LogY : Rat := ((-180462860361 : Rat) / 919048767415)
theorem q11EdgeS003G019082P04LogK_exact : logRed q11EdgeS003G019082P04LogArgument = q11EdgeS003G019082P04LogK := by
  have hBridge1 : q11EdgeS003G019082P04LogArgument = N3.frac (4351083641462917765209582991637745977486761) (1619333313675035703899554933184694025000000) := rfl
  have hInt2 : (1619333313675035703899554933184694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-488429624097701248391339381705051642805159 : Int) * 4351083641462917765209582991637745977486761 + (1312390802727516906409636483504774842221473 : Int) * 1619333313675035703899554933184694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082P04LogArgument.num = (4351083641462917765209582991637745977486761 : Int) ∧ q11EdgeS003G019082P04LogArgument.den = (1619333313675035703899554933184694025000000 : Nat) := N3.canonical hInt2 (-488429624097701248391339381705051642805159) (1312390802727516906409636483504774842221473) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4351083641462917765209582991637745977486761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4351083641462917765209582991637745977486761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4351083641462917765209582991637745977486761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1619333313675035703899554933184694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1619333313675035703899554933184694025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1619333313675035703899554933184694025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3238666627350071407799109866369388050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4351083641462917765209582991637745977486761 : Int) * 1 * (3238666627350071407799109866369388050000000 : Int) = (4351083641462917765209582991637745977486761 : Int) * 1619333313675035703899554933184694025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082P04LogArgument / pow2z (1 : Int)) = N3.frac (4351083641462917765209582991637745977486761) (3238666627350071407799109866369388050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3238666627350071407799109866369388050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3238666627350071407799109866369388049999999 rfl
  have hInt41 : (4 : Int) * 3238666627350071407799109866369388050000000 < (4351083641462917765209582991637745977486761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98584414988467664432309509435685732460282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G019082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G019082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4351083641462917765209582991637745977486761 : Int) - (Nat.log2 1619333313675035703899554933184694025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G019082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G019082P04LogDown_exact : rdn (q11EdgeS003G019082P04LogArgument / pow2z q11EdgeS003G019082P04LogK) = q11EdgeS003G019082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P04LogArgument = N3.frac (4351083641462917765209582991637745977486761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6477333254700142815598219732738776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4351083641462917765209582991637745977486761 : Int) * 1 * (6477333254700142815598219732738776100000000 : Int) = (4351083641462917765209582991637745977486761 : Int) * 1619333313675035703899554933184694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P04LogArgument / pow2z q11EdgeS003G019082P04LogK) = N3.frac (4351083641462917765209582991637745977486761) (6477333254700142815598219732738776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6477333254700142815598219732738776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (738585907054 : Int) * 6477333254700142815598219732738776100000000 ≤ (4351083641462917765209582991637745977486761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 675287726064195997311470373748227199873536 rfl
  have hInt18 : (4351083641462917765209582991637745977486761 : Int) * 1099511627776 < ((738585907054 : Int)+1) * 6477333254700142815598219732738776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5802045528635946818286749358990548900126463 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082P04LogArgument / pow2z q11EdgeS003G019082P04LogK)) = N3.frac (738585907054) 1099511627776 := root129_rdn_cert (738585907054 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P04LogDown = N3.frac (369292953527) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (738585907054 : Int) * 549755813888 = (369292953527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082P04LogArgument / pow2z q11EdgeS003G019082P04LogK)) = q11EdgeS003G019082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P04LogUp_exact : rup (q11EdgeS003G019082P04LogArgument / pow2z q11EdgeS003G019082P04LogK) = q11EdgeS003G019082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G019082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P04LogArgument = N3.frac (4351083641462917765209582991637745977486761) (1619333313675035703899554933184694025000000) := rfl
  have hInt10 : (1619333313675035703899554933184694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6477333254700142815598219732738776100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4351083641462917765209582991637745977486761 : Int) * 1 * (6477333254700142815598219732738776100000000 : Int) = (4351083641462917765209582991637745977486761 : Int) * 1619333313675035703899554933184694025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P04LogArgument / pow2z q11EdgeS003G019082P04LogK) = N3.frac (4351083641462917765209582991637745977486761) (6477333254700142815598219732738776100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6477333254700142815598219732738776100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((738585907055 : Int)-1) * 6477333254700142815598219732738776100000000 < (4351083641462917765209582991637745977486761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675287726064195997311470373748227199873535 rfl
  have hInt18 : (4351083641462917765209582991637745977486761 : Int) * 1099511627776 ≤ (738585907055 : Int) * 6477333254700142815598219732738776100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5802045528635946818286749358990548900126464 rfl
  have hBridge19 : (rup (q11EdgeS003G019082P04LogArgument / pow2z q11EdgeS003G019082P04LogK)) = N3.frac (738585907055) 1099511627776 := root129_rup_cert (738585907055 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P04LogUp = N3.frac (738585907055) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (738585907055 : Int) * 1099511627776 = (738585907055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082P04LogArgument / pow2z q11EdgeS003G019082P04LogK)) = q11EdgeS003G019082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P04LogY_exact : logCoordinate q11EdgeS003G019082P04LogDown = q11EdgeS003G019082P04LogY := by
  have hBridge1 : q11EdgeS003G019082P04LogDown = N3.frac (369292953527) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((369292953527 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-180462860361 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082P04LogDown - (1 : Rat)) = N3.frac (-180462860361) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((369292953527 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (919048767415 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082P04LogDown + (1 : Rat)) = N3.frac (919048767415) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-180462860361 : Int) * 549755813888 * (919048767415 : Int) = (-180462860361 : Int) * 549755813888 * (919048767415 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082P04LogDown - (1 : Rat)) / (q11EdgeS003G019082P04LogDown + (1 : Rat))) = N3.frac (-180462860361) (919048767415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082P04LogDown = ((q11EdgeS003G019082P04LogDown - (1 : Rat)) / (q11EdgeS003G019082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082P04LogDown = N3.frac (-180462860361) (919048767415) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt23 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-180462860361 : Int) * 919048767415 = (-180462860361 : Int) * 919048767415 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082P04LogDown = q11EdgeS003G019082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082P04LogH0 : Rat := ((4791322620678717669405382726950187152278938252214164108838433338123823237701708397324200515014253861362227674366861415876 : Rat) / 4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875)
def q11EdgeS003G019082P04LogH1 : Rat := ((5732081465931756862806034483434378417001333450400031083367944381059658490417756870683239091699243 : Rat) / 16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625)
def q11EdgeS003G019082P04LogH2 : Rat := ((1363367278932629857802994063752261542918332109977661839919628326295227936 : Rat) / 6628633796130690096037131452996175547975764810175845621654363598379046875)
def q11EdgeS003G019082P04LogH3 : Rat := ((8090548724672203111060898187329935225919848712087 : Rat) / 54934471776312335724892016713948838955541698198125)
def q11EdgeS003G019082P04LogH4 : Rat := ((9584258601484402489057364 : Rat) / 83620413051816045812440275)
def q11EdgeS003G019082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P04LogP1 : Rat := ((32566843969673785050321 : Rat) / 844650636887030765782225)
def q11EdgeS003G019082P04LogP2 : Rat := ((1060599326145077778166351627022134072502203041 : Rat) / 713434698393666697725870346934400505916125950625)
def q11EdgeS003G019082P04LogP3 : Rat := ((34540372768907906229249848284927398554699868674426015267363544226161 : Rat) / 602603072375517281457921041181470504361433164561440511059487599852640625)
def q11EdgeS003G019082P04LogP4 : Rat := ((1124870930619393063502667664715042701612728157525832973532490587074928194788433798389647681 : Rat) / 508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625)
def q11EdgeS003G019082P04LogP5 : Rat := ((36633496083503519641164304307027025791581707173388451365260564686159424862894501803964646048806431820508045955601 : Rat) / 429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625)
def q11EdgeS003G019082P04LogP6 : Rat := ((1193037351015114821018182343258786321861119332837277570064990461538207794097005261611179443887489968097422142431308738004349000316797921 : Rat) / 363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625)
theorem q11EdgeS003G019082P04LogH6_exact : hsum (q11EdgeS003G019082P04LogY ^ 2) 6 0 = q11EdgeS003G019082P04LogH6 := by
  have hBridge1 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt2 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge6 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge8 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082P04LogH5_exact : hsum (q11EdgeS003G019082P04LogY ^ 2) 5 1 = q11EdgeS003G019082P04LogH5 := by
  have hBridge1 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt2 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge6 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge8 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32566843969673785050321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 844650636887030765782225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH6)) = q11EdgeS003G019082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 5 0 q11EdgeS003G019082P04LogH6 q11EdgeS003G019082P04LogH5 q11EdgeS003G019082P04LogH6_exact hBridge32
theorem q11EdgeS003G019082P04LogH4_exact : hsum (q11EdgeS003G019082P04LogY ^ 2) 4 2 = q11EdgeS003G019082P04LogH4 := by
  have hBridge1 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt2 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge6 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge8 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P04LogH4 = N3.frac (9584258601484402489057364) (83620413051816045812440275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9291157005757338423604475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32566843969673785050321 : Int) * (1 : Int) * (9291157005757338423604475 : Int) = (32566843969673785050321 : Int) * 844650636887030765782225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH5) = N3.frac (32566843969673785050321) (9291157005757338423604475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9291157005757338423604475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83620413051816045812440275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9291157005757338423604475 + (32566843969673785050321 : Int) * 9) * (83620413051816045812440275 : Int) = (9584258601484402489057364 : Int) * 9 * 9291157005757338423604475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH5)) = N3.frac (9584258601484402489057364) (83620413051816045812440275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83620413051816045812440275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83620413051816045812440275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9584258601484402489057364 : Int) * 83620413051816045812440275 = (9584258601484402489057364 : Int) * 83620413051816045812440275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH5)) = q11EdgeS003G019082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 4 1 q11EdgeS003G019082P04LogH5 q11EdgeS003G019082P04LogH4 q11EdgeS003G019082P04LogH5_exact hBridge32
theorem q11EdgeS003G019082P04LogH3_exact : hsum (q11EdgeS003G019082P04LogY ^ 2) 3 3 = q11EdgeS003G019082P04LogH3 := by
  have hBridge1 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt2 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge6 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge8 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P04LogH3 = N3.frac (8090548724672203111060898187329935225919848712087) (54934471776312335724892016713948838955541698198125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P04LogH4 = N3.frac (9584258601484402489057364) (83620413051816045812440275) := rfl
  have hInt19 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83620413051816045812440275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7847781682330333674984573816278405565077385456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32566843969673785050321 : Int) * (9584258601484402489057364 : Int) * (7847781682330333674984573816278405565077385456875 : Int) = (34681006048838490868046338721647094406066179316 : Int) * 844650636887030765782225 * 83620413051816045812440275 := rfl
  have hBridge23 : ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH4) = N3.frac (34681006048838490868046338721647094406066179316) (7847781682330333674984573816278405565077385456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7847781682330333674984573816278405565077385456875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54934471776312335724892016713948838955541698198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7847781682330333674984573816278405565077385456875 + (34681006048838490868046338721647094406066179316 : Int) * 7) * (54934471776312335724892016713948838955541698198125 : Int) = (8090548724672203111060898187329935225919848712087 : Int) * 7 * 7847781682330333674984573816278405565077385456875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH4)) = N3.frac (8090548724672203111060898187329935225919848712087) (54934471776312335724892016713948838955541698198125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54934471776312335724892016713948838955541698198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54934471776312335724892016713948838955541698198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8090548724672203111060898187329935225919848712087 : Int) * 54934471776312335724892016713948838955541698198125 = (8090548724672203111060898187329935225919848712087 : Int) * 54934471776312335724892016713948838955541698198125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH4)) = q11EdgeS003G019082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 3 2 q11EdgeS003G019082P04LogH4 q11EdgeS003G019082P04LogH3 q11EdgeS003G019082P04LogH4_exact hBridge32
theorem q11EdgeS003G019082P04LogH2_exact : hsum (q11EdgeS003G019082P04LogY ^ 2) 2 4 = q11EdgeS003G019082P04LogH2 := by
  have hBridge1 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt2 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge6 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge8 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P04LogH2 = N3.frac (1363367278932629857802994063752261542918332109977661839919628326295227936) (6628633796130690096037131452996175547975764810175845621654363598379046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P04LogH3 = N3.frac (8090548724672203111060898187329935225919848712087) (54934471776312335724892016713948838955541698198125) := rfl
  have hInt19 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54934471776312335724892016713948838955541698198125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6628633796130690096037131452996175547975764810175845621654363598379046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32566843969673785050321 : Int) * (8090548724672203111060898187329935225919848712087 : Int) * (6628633796130690096037131452996175547975764810175845621654363598379046875 : Int) = (37640519706491838595567773153026433323179147942492715588755606619418561 : Int) * 844650636887030765782225 * 54934471776312335724892016713948838955541698198125 := rfl
  have hBridge23 : ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH3) = N3.frac (37640519706491838595567773153026433323179147942492715588755606619418561) (6628633796130690096037131452996175547975764810175845621654363598379046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6628633796130690096037131452996175547975764810175845621654363598379046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6628633796130690096037131452996175547975764810175845621654363598379046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6628633796130690096037131452996175547975764810175845621654363598379046875 + (37640519706491838595567773153026433323179147942492715588755606619418561 : Int) * 5) * (6628633796130690096037131452996175547975764810175845621654363598379046875 : Int) = (1363367278932629857802994063752261542918332109977661839919628326295227936 : Int) * 5 * 6628633796130690096037131452996175547975764810175845621654363598379046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH3)) = N3.frac (1363367278932629857802994063752261542918332109977661839919628326295227936) (6628633796130690096037131452996175547975764810175845621654363598379046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6628633796130690096037131452996175547975764810175845621654363598379046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6628633796130690096037131452996175547975764810175845621654363598379046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1363367278932629857802994063752261542918332109977661839919628326295227936 : Int) * 6628633796130690096037131452996175547975764810175845621654363598379046875 = (1363367278932629857802994063752261542918332109977661839919628326295227936 : Int) * 6628633796130690096037131452996175547975764810175845621654363598379046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH3)) = q11EdgeS003G019082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 2 3 q11EdgeS003G019082P04LogH3 q11EdgeS003G019082P04LogH2 q11EdgeS003G019082P04LogH3_exact hBridge32
theorem q11EdgeS003G019082P04LogH1_exact : hsum (q11EdgeS003G019082P04LogY ^ 2) 1 5 = q11EdgeS003G019082P04LogH1 := by
  have hBridge1 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt2 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge6 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge8 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P04LogH1 = N3.frac (5732081465931756862806034483434378417001333450400031083367944381059658490417756870683239091699243) (16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P04LogH2 = N3.frac (1363367278932629857802994063752261542918332109977661839919628326295227936) (6628633796130690096037131452996175547975764810175845621654363598379046875) := rfl
  have hInt19 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6628633796130690096037131452996175547975764810175845621654363598379046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5598879757592683841008407308432893023694782548716617555213876340483882061699465775244159316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32566843969673785050321 : Int) * (1363367278932629857802994063752261542918332109977661839919628326295227936 : Int) * (5598879757592683841008407308432893023694782548716617555213876340483882061699465775244159316796875 : Int) = (44400569446357673932542391667161797768850300561137842718022680191925476239430365146359924967456 : Int) * 844650636887030765782225 * 6628633796130690096037131452996175547975764810175845621654363598379046875 := rfl
  have hBridge23 : ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH2) = N3.frac (44400569446357673932542391667161797768850300561137842718022680191925476239430365146359924967456) (5598879757592683841008407308432893023694782548716617555213876340483882061699465775244159316796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5598879757592683841008407308432893023694782548716617555213876340483882061699465775244159316796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5598879757592683841008407308432893023694782548716617555213876340483882061699465775244159316796875 + (44400569446357673932542391667161797768850300561137842718022680191925476239430365146359924967456 : Int) * 3) * (16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625 : Int) = (5732081465931756862806034483434378417001333450400031083367944381059658490417756870683239091699243 : Int) * 3 * 5598879757592683841008407308432893023694782548716617555213876340483882061699465775244159316796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH2)) = N3.frac (5732081465931756862806034483434378417001333450400031083367944381059658490417756870683239091699243) (16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5732081465931756862806034483434378417001333450400031083367944381059658490417756870683239091699243 : Int) * 16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625 = (5732081465931756862806034483434378417001333450400031083367944381059658490417756870683239091699243 : Int) * 16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH2)) = q11EdgeS003G019082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 1 4 q11EdgeS003G019082P04LogH2 q11EdgeS003G019082P04LogH1 q11EdgeS003G019082P04LogH2_exact hBridge32
theorem q11EdgeS003G019082P04LogH0_exact : hsum (q11EdgeS003G019082P04LogY ^ 2) 0 6 = q11EdgeS003G019082P04LogH0 := by
  have hBridge1 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt2 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge6 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge8 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P04LogH0 = N3.frac (4791322620678717669405382726950187152278938252214164108838433338123823237701708397324200515014253861362227674366861415876) (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P04LogH1 = N3.frac (5732081465931756862806034483434378417001333450400031083367944381059658490417756870683239091699243) (16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625) := rfl
  have hInt19 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32566843969673785050321 : Int) * (5732081465931756862806034483434378417001333450400031083367944381059658490417756870683239091699243 : Int) * (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 : Int) = (62225267574152835250671988259532872731555645748906270901865253725109070496270593609929320377438593199155771926050869001 : Int) * 844650636887030765782225 * 16796639272778051523025221925298679071084347646149852665641629021451646185098397325732477950390625 := rfl
  have hBridge23 : ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH1) = N3.frac (62225267574152835250671988259532872731555645748906270901865253725109070496270593609929320377438593199155771926050869001) (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 + (62225267574152835250671988259532872731555645748906270901865253725109070496270593609929320377438593199155771926050869001 : Int) * 1) * (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 : Int) = (4791322620678717669405382726950187152278938252214164108838433338123823237701708397324200515014253861362227674366861415876 : Int) * 1 * 4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH1)) = N3.frac (4791322620678717669405382726950187152278938252214164108838433338123823237701708397324200515014253861362227674366861415876) (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4791322620678717669405382726950187152278938252214164108838433338123823237701708397324200515014253861362227674366861415876 : Int) * 4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 = (4791322620678717669405382726950187152278938252214164108838433338123823237701708397324200515014253861362227674366861415876 : Int) * 4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P04LogY ^ 2) * q11EdgeS003G019082P04LogH1)) = q11EdgeS003G019082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 0 5 q11EdgeS003G019082P04LogH1 q11EdgeS003G019082P04LogH0 q11EdgeS003G019082P04LogH1_exact hBridge32
theorem q11EdgeS003G019082P04LogP0_exact : (q11EdgeS003G019082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P04LogP0 := by
  have hBridge1 : q11EdgeS003G019082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082P04LogP1_exact : (q11EdgeS003G019082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P04LogP1 := by
  have hBridge1 : q11EdgeS003G019082P04LogP1 = N3.frac (32566843969673785050321) (844650636887030765782225) := rfl
  have hBridge2 : q11EdgeS003G019082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt4 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge8 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge10 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32566843969673785050321 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 1 * 844650636887030765782225 := rfl
  have hBridge15 : (q11EdgeS003G019082P04LogP0 * (q11EdgeS003G019082P04LogY ^ 2)) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32566843969673785050321 : Int) * 844650636887030765782225 = (32566843969673785050321 : Int) * 844650636887030765782225 := rfl
  have hBridge19 : (q11EdgeS003G019082P04LogP0 * (q11EdgeS003G019082P04LogY ^ 2)) = q11EdgeS003G019082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 0 q11EdgeS003G019082P04LogP0 q11EdgeS003G019082P04LogP1 q11EdgeS003G019082P04LogP0_exact hBridge19
theorem q11EdgeS003G019082P04LogP2_exact : (q11EdgeS003G019082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P04LogP2 := by
  have hBridge1 : q11EdgeS003G019082P04LogP2 = N3.frac (1060599326145077778166351627022134072502203041) (713434698393666697725870346934400505916125950625) := rfl
  have hBridge2 : q11EdgeS003G019082P04LogP1 = N3.frac (32566843969673785050321) (844650636887030765782225) := rfl
  have hBridge3 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt4 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge8 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge10 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge9.trans hBridge8
  have hInt11 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (713434698393666697725870346934400505916125950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32566843969673785050321 : Int) * (32566843969673785050321 : Int) * (713434698393666697725870346934400505916125950625 : Int) = (1060599326145077778166351627022134072502203041 : Int) * 844650636887030765782225 * 844650636887030765782225 := rfl
  have hBridge15 : (q11EdgeS003G019082P04LogP1 * (q11EdgeS003G019082P04LogY ^ 2)) = N3.frac (1060599326145077778166351627022134072502203041) (713434698393666697725870346934400505916125950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (713434698393666697725870346934400505916125950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (713434698393666697725870346934400505916125950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1060599326145077778166351627022134072502203041 : Int) * 713434698393666697725870346934400505916125950625 = (1060599326145077778166351627022134072502203041 : Int) * 713434698393666697725870346934400505916125950625 := rfl
  have hBridge19 : (q11EdgeS003G019082P04LogP1 * (q11EdgeS003G019082P04LogY ^ 2)) = q11EdgeS003G019082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 1 q11EdgeS003G019082P04LogP1 q11EdgeS003G019082P04LogP2 q11EdgeS003G019082P04LogP1_exact hBridge19
theorem q11EdgeS003G019082P04LogP3_exact : (q11EdgeS003G019082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P04LogP3 := by
  have hBridge1 : q11EdgeS003G019082P04LogP3 = N3.frac (34540372768907906229249848284927398554699868674426015267363544226161) (602603072375517281457921041181470504361433164561440511059487599852640625) := rfl
  have hBridge2 : q11EdgeS003G019082P04LogP2 = N3.frac (1060599326145077778166351627022134072502203041) (713434698393666697725870346934400505916125950625) := rfl
  have hBridge3 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt4 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge8 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge10 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge9.trans hBridge8
  have hInt11 : (713434698393666697725870346934400505916125950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (602603072375517281457921041181470504361433164561440511059487599852640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1060599326145077778166351627022134072502203041 : Int) * (32566843969673785050321 : Int) * (602603072375517281457921041181470504361433164561440511059487599852640625 : Int) = (34540372768907906229249848284927398554699868674426015267363544226161 : Int) * 713434698393666697725870346934400505916125950625 * 844650636887030765782225 := rfl
  have hBridge15 : (q11EdgeS003G019082P04LogP2 * (q11EdgeS003G019082P04LogY ^ 2)) = N3.frac (34540372768907906229249848284927398554699868674426015267363544226161) (602603072375517281457921041181470504361433164561440511059487599852640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (602603072375517281457921041181470504361433164561440511059487599852640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (602603072375517281457921041181470504361433164561440511059487599852640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34540372768907906229249848284927398554699868674426015267363544226161 : Int) * 602603072375517281457921041181470504361433164561440511059487599852640625 = (34540372768907906229249848284927398554699868674426015267363544226161 : Int) * 602603072375517281457921041181470504361433164561440511059487599852640625 := rfl
  have hBridge19 : (q11EdgeS003G019082P04LogP2 * (q11EdgeS003G019082P04LogY ^ 2)) = q11EdgeS003G019082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 2 q11EdgeS003G019082P04LogP2 q11EdgeS003G019082P04LogP3 q11EdgeS003G019082P04LogP2_exact hBridge19
theorem q11EdgeS003G019082P04LogP4_exact : (q11EdgeS003G019082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P04LogP4 := by
  have hBridge1 : q11EdgeS003G019082P04LogP4 = N3.frac (1124870930619393063502667664715042701612728157525832973532490587074928194788433798389647681) (508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625) := rfl
  have hBridge2 : q11EdgeS003G019082P04LogP3 = N3.frac (34540372768907906229249848284927398554699868674426015267363544226161) (602603072375517281457921041181470504361433164561440511059487599852640625) := rfl
  have hBridge3 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt4 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge8 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge10 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge9.trans hBridge8
  have hInt11 : (602603072375517281457921041181470504361433164561440511059487599852640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34540372768907906229249848284927398554699868674426015267363544226161 : Int) * (32566843969673785050321 : Int) * (508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625 : Int) = (1124870930619393063502667664715042701612728157525832973532490587074928194788433798389647681 : Int) * 602603072375517281457921041181470504361433164561440511059487599852640625 * 844650636887030765782225 := rfl
  have hBridge15 : (q11EdgeS003G019082P04LogP3 * (q11EdgeS003G019082P04LogY ^ 2)) = N3.frac (1124870930619393063502667664715042701612728157525832973532490587074928194788433798389647681) (508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1124870930619393063502667664715042701612728157525832973532490587074928194788433798389647681 : Int) * 508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625 = (1124870930619393063502667664715042701612728157525832973532490587074928194788433798389647681 : Int) * 508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625 := rfl
  have hBridge19 : (q11EdgeS003G019082P04LogP3 * (q11EdgeS003G019082P04LogY ^ 2)) = q11EdgeS003G019082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 3 q11EdgeS003G019082P04LogP3 q11EdgeS003G019082P04LogP4 q11EdgeS003G019082P04LogP3_exact hBridge19
theorem q11EdgeS003G019082P04LogP5_exact : (q11EdgeS003G019082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P04LogP5 := by
  have hBridge1 : q11EdgeS003G019082P04LogP5 = N3.frac (36633496083503519641164304307027025791581707173388451365260564686159424862894501803964646048806431820508045955601) (429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625) := rfl
  have hBridge2 : q11EdgeS003G019082P04LogP4 = N3.frac (1124870930619393063502667664715042701612728157525832973532490587074928194788433798389647681) (508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625) := rfl
  have hBridge3 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt4 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge8 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge10 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge9.trans hBridge8
  have hInt11 : (508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1124870930619393063502667664715042701612728157525832973532490587074928194788433798389647681 : Int) * (32566843969673785050321 : Int) * (429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625 : Int) = (36633496083503519641164304307027025791581707173388451365260564686159424862894501803964646048806431820508045955601 : Int) * 508989068872062167364400664402990274881343868065147050473988758225807460154496888658559937890625 * 844650636887030765782225 := rfl
  have hBridge15 : (q11EdgeS003G019082P04LogP4 * (q11EdgeS003G019082P04LogY ^ 2)) = N3.frac (36633496083503519641164304307027025791581707173388451365260564686159424862894501803964646048806431820508045955601) (429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36633496083503519641164304307027025791581707173388451365260564686159424862894501803964646048806431820508045955601 : Int) * 429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625 = (36633496083503519641164304307027025791581707173388451365260564686159424862894501803964646048806431820508045955601 : Int) * 429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625 := rfl
  have hBridge19 : (q11EdgeS003G019082P04LogP4 * (q11EdgeS003G019082P04LogY ^ 2)) = q11EdgeS003G019082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 4 q11EdgeS003G019082P04LogP4 q11EdgeS003G019082P04LogP5 q11EdgeS003G019082P04LogP4_exact hBridge19
theorem q11EdgeS003G019082P04LogP6_exact : (q11EdgeS003G019082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P04LogP6 := by
  have hBridge1 : q11EdgeS003G019082P04LogP6 = N3.frac (1193037351015114821018182343258786321861119332837277570064990461538207794097005261611179443887489968097422142431308738004349000316797921) (363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625) := rfl
  have hBridge2 : q11EdgeS003G019082P04LogP5 = N3.frac (36633496083503519641164304307027025791581707173388451365260564686159424862894501803964646048806431820508045955601) (429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625) := rfl
  have hBridge3 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hInt4 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge8 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge10 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge9.trans hBridge8
  have hInt11 : (429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36633496083503519641164304307027025791581707173388451365260564686159424862894501803964646048806431820508045955601 : Int) * (32566843969673785050321 : Int) * (363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625 : Int) = (1193037351015114821018182343258786321861119332837277570064990461538207794097005261611179443887489968097422142431308738004349000316797921 : Int) * 429917941191324075832246430790059479958852964224114348903324371308974015200494345792206472239710478923915627494619140625 * 844650636887030765782225 := rfl
  have hBridge15 : (q11EdgeS003G019082P04LogP5 * (q11EdgeS003G019082P04LogY ^ 2)) = N3.frac (1193037351015114821018182343258786321861119332837277570064990461538207794097005261611179443887489968097422142431308738004349000316797921) (363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1193037351015114821018182343258786321861119332837277570064990461538207794097005261611179443887489968097422142431308738004349000316797921 : Int) * 363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625 = (1193037351015114821018182343258786321861119332837277570064990461538207794097005261611179443887489968097422142431308738004349000316797921 : Int) * 363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625 := rfl
  have hBridge19 : (q11EdgeS003G019082P04LogP5 * (q11EdgeS003G019082P04LogY ^ 2)) = q11EdgeS003G019082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04LogY ^ 2) 5 q11EdgeS003G019082P04LogP5 q11EdgeS003G019082P04LogP6 q11EdgeS003G019082P04LogP5_exact hBridge19
def q11EdgeS003G019082P04LogPositive : QI := ⟨((543384361733 : Rat) / 549755813888), ((271692181605 : Rat) / 274877906944)⟩
theorem q11EdgeS003G019082P04LogPositive_exact : logPos q11EdgeS003G019082P04LogArgument q11EdgeS003G019082P04LogK = q11EdgeS003G019082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082P04LogArgument q11EdgeS003G019082P04LogK q11EdgeS003G019082P04LogDown q11EdgeS003G019082P04LogUp q11EdgeS003G019082P04LogY q11EdgeS003G019082P04LogH0 q11EdgeS003G019082P04LogP6 q11EdgeS003G019082P04LogPositive
    q11EdgeS003G019082P04LogDown_exact q11EdgeS003G019082P04LogUp_exact q11EdgeS003G019082P04LogY_exact q11EdgeS003G019082P04LogH0_exact q11EdgeS003G019082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P04LogDown = N3.frac (369292953527) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082P04LogUp = N3.frac (738585907055) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082P04LogY = N3.frac (-180462860361) (919048767415) := rfl
  have hBridge7 : q11EdgeS003G019082P04LogH0 = N3.frac (4791322620678717669405382726950187152278938252214164108838433338123823237701708397324200515014253861362227674366861415876) (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875) := rfl
  have hBridge8 : q11EdgeS003G019082P04LogP6 = N3.frac (1193037351015114821018182343258786321861119332837277570064990461538207794097005261611179443887489968097422142431308738004349000316797921) (363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (369292953527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369292953526 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (919048767415 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919048767414 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-180462860361 : Int) * 1 < (0 : Int) * 919048767415 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180462860360 rfl
  have hBridge16 : q11EdgeS003G019082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G019082P04LogY) = N3.frac (180462860361) (919048767415) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-180462860361) (919048767415))
  have hInt18 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-180462860361 : Int) * (4791322620678717669405382726950187152278938252214164108838433338123823237701708397324200515014253861362227674366861415876 : Int) * (4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125 : Int) = (-864655785040043997818446944955373015464530276730666096639648201407846610672810313077458303586981578507616746039156690779069336491236 : Int) * 919048767415 * 4729097353104564834154710738690654279547382606465257837936568084398714167205437803714271194636815268163071902440810546875 := rfl
  have hBridge22 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0) = N3.frac (-864655785040043997818446944955373015464530276730666096639648201407846610672810313077458303586981578507616746039156690779069336491236) (4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-864655785040043997818446944955373015464530276730666096639648201407846610672810313077458303586981578507616746039156690779069336491236 : Int) * (4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125 : Int) = (-1729311570080087995636893889910746030929060553461332193279296402815693221345620626154916607173963157015233492078313381558138672982472 : Int) * 1 * 4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0)) = N3.frac (-1729311570080087995636893889910746030929060553461332193279296402815693221345620626154916607173963157015233492078313381558138672982472) (4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333734604280643757924691444136244204920604874866584360870702034419326170930573229970172747318229301475902433124973713568614512208310928607722741165771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180462860361 : Int) * (1193037351015114821018182343258786321861119332837277570064990461538207794097005261611179443887489968097422142431308738004349000316797921 : Int) * (333734604280643757924691444136244204920604874866584360870702034419326170930573229970172747318229301475902433124973713568614512208310928607722741165771484375 : Int) = (215298932881698007545785748053546125688359979796971104062035767355366534412329700614420549858781737107553436933650721820957967454880247980078109481 : Int) * 919048767415 * 363130462836412918932276944972332760615179389290541221426966375035825629142817395103369447587029928225000287619773928934946638909214785400390625 := rfl
  have hBridge32 : ((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) = N3.frac (215298932881698007545785748053546125688359979796971104062035767355366534412329700614420549858781737107553436933650721820957967454880247980078109481) (333734604280643757924691444136244204920604874866584360870702034419326170930573229970172747318229301475902433124973713568614512208310928607722741165771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (919048767415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-180462860361 : Int) * (-180462860361 : Int) * (844650636887030765782225 : Int) = (32566843969673785050321 : Int) * 919048767415 * 919048767415 := rfl
  have hBridge37 : (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) = N3.frac (32566843969673785050321) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G019082P04LogY ^ 2) = (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogY) := pow_two q11EdgeS003G019082P04LogY
  have hBridge39 : (q11EdgeS003G019082P04LogY ^ 2) = N3.frac (32566843969673785050321) (844650636887030765782225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 844650636887030765782225 - (32566843969673785050321 : Int) * 1) * (844650636887030765782225 : Int) = (812083792917356980731904 : Int) * 1 * 844650636887030765782225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2)) = N3.frac (812083792917356980731904) (844650636887030765782225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (333734604280643757924691444136244204920604874866584360870702034419326170930573229970172747318229301475902433124973713568614512208310928607722741165771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (844650636887030765782225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (320866937685440325218612632465566916575437232268801462828443565078892902479721289872856151943266377378680592312948282884703832790690288664943001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (812083792917356980731904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (215298932881698007545785748053546125688359979796971104062035767355366534412329700614420549858781737107553436933650721820957967454880247980078109481 : Int) * 844650636887030765782225 * (320866937685440325218612632465566916575437232268801462828443565078892902479721289872856151943266377378680592312948282884703832790690288664943001600000000000 : Int) = (215298932881698007545785748053546125688359979796971104062035767355366534412329700614420549858781737107553436933650721820957967454880247980078109481 : Int) * 333734604280643757924691444136244204920604874866584360870702034419326170930573229970172747318229301475902433124973713568614512208310928607722741165771484375 * (812083792917356980731904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2))) = N3.frac (215298932881698007545785748053546125688359979796971104062035767355366534412329700614420549858781737107553436933650721820957967454880247980078109481) (320866937685440325218612632465566916575437232268801462828443565078892902479721289872856151943266377378680592312948282884703832790690288664943001600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (320866937685440325218612632465566916575437232268801462828443565078892902479721289872856151943266377378680592312948282884703832790690288664943001600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (160433468842720162609306316232783458287718616134400731414221782539446451239860644936428075971633188689340296156474141442351916395345144332471500800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (215298932881698007545785748053546125688359979796971104062035767355366534412329700614420549858781737107553436933650721820957967454880247980078109481 : Int) * (160433468842720162609306316232783458287718616134400731414221782539446451239860644936428075971633188689340296156474141442351916395345144332471500800000000000 : Int) = (215298932881698007545785748053546125688359979796971104062035767355366534412329700614420549858781737107553436933650721820957967454880247980078109481 : Int) * 1 * 320866937685440325218612632465566916575437232268801462828443565078892902479721289872856151943266377378680592312948282884703832790690288664943001600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2)))) = N3.frac (215298932881698007545785748053546125688359979796971104062035767355366534412329700614420549858781737107553436933650721820957967454880247980078109481) (160433468842720162609306316232783458287718616134400731414221782539446451239860644936428075971633188689340296156474141442351916395345144332471500800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G019082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G019082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G019082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G019082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((738585907055 : Int) * 549755813888 - (369292953527 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G019082P04LogUp - q11EdgeS003G019082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (738585907054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (369292953527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (738585907054 : Int) = (1 : Int) * 1099511627776 * (369292953527 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G019082P04LogUp - q11EdgeS003G019082P04LogDown) / q11EdgeS003G019082P04LogDown) = N3.frac (1) (738585907054) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (160433468842720162609306316232783458287718616134400731414221782539446451239860644936428075971633188689340296156474141442351916395345144332471500800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (352953631453984357740473895712123608232980955495681609111287921586782192727693418860141767137593015116548651544243111173174216069759317531437301760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1729311570080087995636893889910746030929060553461332193279296402815693221345620626154916607173963157015233492078313381558138672982472 : Int) * 160433468842720162609306316232783458287718616134400731414221782539446451239860644936428075971633188689340296156474141442351916395345144332471500800000000000 - (215298932881698007545785748053546125688359979796971104062035767355366534412329700614420549858781737107553436933650721820957967454880247980078109481 : Int) * 4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125) * (352953631453984357740473895712123608232980955495681609111287921586782192727693418860141767137593015116548651544243111173174216069759317531437301760000000000 : Int) = (-140434590370308416726126234842724651531143517647772117500481161017934903231886868229905967662578693078466169318634704516028494306437675998552548972684159527 : Int) * 4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125 * 160433468842720162609306316232783458287718616134400731414221782539446451239860644936428075971633188689340296156474141442351916395345144332471500800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2))))) = N3.frac (-140434590370308416726126234842724651531143517647772117500481161017934903231886868229905967662578693078466169318634704516028494306437675998552548972684159527) (352953631453984357740473895712123608232980955495681609111287921586782192727693418860141767137593015116548651544243111173174216069759317531437301760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G019082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (352953631453984357740473895712123608232980955495681609111287921586782192727693418860141767137593015116548651544243111173174216069759317531437301760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-140434590370308416726126234842724651531143517647772117500481161017934903231886868229905967662578693078466169318634704516028494306437675998552548972684159527 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 352953631453984357740473895712123608232980955495681609111287921586782192727693418860141767137593015116548651544243111173174216069759317531437301760000000000) * (17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000 : Int) = (17034328059137605404610604496833781212039083675958804739493036496885577362085874570000694834834627844223112085296015477751296495622976807967953836647497030785038933 : Int) * 352953631453984357740473895712123608232980955495681609111287921586782192727693418860141767137593015116548651544243111173174216069759317531437301760000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2))))) + ((q11EdgeS003G019082P04LogK : Rat) * L2.lo)) = N3.frac (17034328059137605404610604496833781212039083675958804739493036496885577362085874570000694834834627844223112085296015477751296495622976807967953836647497030785038933) (17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (160433468842720162609306316232783458287718616134400731414221782539446451239860644936428075971633188689340296156474141442351916395345144332471500800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1729311570080087995636893889910746030929060553461332193279296402815693221345620626154916607173963157015233492078313381558138672982472 : Int) * 160433468842720162609306316232783458287718616134400731414221782539446451239860644936428075971633188689340296156474141442351916395345144332471500800000000000 + (215298932881698007545785748053546125688359979796971104062035767355366534412329700614420549858781737107553436933650721820957967454880247980078109481 : Int) * 4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125) * (1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000 : Int) = (-702172947114965560233275008206336800477702823094941031969041515724887634341370584078276424795641368499132630226997910039826591471113095985397289301702389053 : Int) * 4346271093356289334439840797809509966597916828561305225975770724921865946781055828589045650276004630786323923158246063099000830078125 * 160433468842720162609306316232783458287718616134400731414221782539446451239860644936428075971633188689340296156474141442351916395345144332471500800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2))))) = N3.frac (-702172947114965560233275008206336800477702823094941031969041515724887634341370584078276424795641368499132630226997910039826591471113095985397289301702389053) (1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (738585907054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-702172947114965560233275008206336800477702823094941031969041515724887634341370584078276424795641368499132630226997910039826591471113095985397289301702389053 : Int) * 738585907054 + (1 : Int) * 1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000) * (1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000 : Int) = (-702172947112576172430969033733718211971329908695667546508510463606277736747523079899496173754855431488983959089363117590031124735275532980538102101702389053 : Int) * 1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000 * 738585907054 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2))))) + ((q11EdgeS003G019082P04LogUp - q11EdgeS003G019082P04LogDown) / q11EdgeS003G019082P04LogDown)) = N3.frac (-702172947112576172430969033733718211971329908695667546508510463606277736747523079899496173754855431488983959089363117590031124735275532980538102101702389053) (1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G019082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-702172947112576172430969033733718211971329908695667546508510463606277736747523079899496173754855431488983959089363117590031124735275532980538102101702389053 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000) * (17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000 : Int) = (17034328105416569381204273215529532083736275262875936351565547737494499193170094691738014038792781829496044753022444531865328070938946320897215408155465797946312107 : Int) * 1764768157269921788702369478560618041164904777478408045556439607933910963638467094300708835687965075582743257721215555865871080348796587657186508800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2))))) + ((q11EdgeS003G019082P04LogUp - q11EdgeS003G019082P04LogDown) / q11EdgeS003G019082P04LogDown)) + ((q11EdgeS003G019082P04LogK : Rat) * L2.hi)) = N3.frac (17034328105416569381204273215529532083736275262875936351565547737494499193170094691738014038792781829496044753022444531865328070938946320897215408155465797946312107) (17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1086768723466 : Int) * 17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000 ≤ (17034328059137605404610604496833781212039083675958804739493036496885577362085874570000694834834627844223112085296015477751296495622976807967953836647497030785038933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12642298400002536909090166827644914946123612271794629498087688883924427128461772609071297813473662062369754681109705719597267464981394174232071034584940370364203008 rfl
  have hInt115 : (17034328059137605404610604496833781212039083675958804739493036496885577362085874570000694834834627844223112085296015477751296495622976807967953836647497030785038933 : Int) * 1099511627776 < ((1086768723466 : Int)+1) * 17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4591765635836543058706410111423620612127410945767949071799416662305172125820132608709061910041621878867972445074039943155379804049822502107640965415059629635796991 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2))))) + ((q11EdgeS003G019082P04LogK : Rat) * L2.lo))) = N3.frac (1086768723466) 1099511627776 := root129_rdn_cert (1086768723466 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1086768726420 : Int)-1) * 17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000 < (17034328105416569381204273215529532083736275262875936351565547737494499193170094691738014038792781829496044753022444531865328070938946320897215408155465797946312107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4710214258570048634655750392609460929840015220173919727437846791671210232888383534203464808343912712493701405207610508553062704240817373473097171444342623706284031 rfl
  have hInt119 : (17034328105416569381204273215529532083736275262875936351565547737494499193170094691738014038792781829496044753022444531865328070938946320897215408155465797946312107 : Int) * 1099511627776 ≤ (1086768726420 : Int) * 17234064035839079967796576939068535558251023217562578569887105546229599254281905217780359723515283941237727126183745662752647269031216676339712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12523849777269031333140826546459074628411007997388658842449258754558389021393521683576894915171371228744025720976135154199584564790399302866614828555657376293715968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2))))) + ((q11EdgeS003G019082P04LogUp - q11EdgeS003G019082P04LogDown) / q11EdgeS003G019082P04LogDown)) + ((q11EdgeS003G019082P04LogK : Rat) * L2.hi))) = N3.frac (1086768726420) 1099511627776 := root129_rup_cert (1086768726420 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G019082P04LogPositive.lo = N3.frac (543384361733) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G019082P04LogPositive.hi = N3.frac (271692181605) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1086768723466 : Int) * 549755813888 = (543384361733 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2))))) + ((q11EdgeS003G019082P04LogK : Rat) * L2.lo))) = q11EdgeS003G019082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1086768726420 : Int) * 274877906944 = (271692181605 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G019082P04LogY * q11EdgeS003G019082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P04LogY) * q11EdgeS003G019082P04LogP6) / ((1 : Rat) - (q11EdgeS003G019082P04LogY ^ 2))))) + ((q11EdgeS003G019082P04LogUp - q11EdgeS003G019082P04LogDown) / q11EdgeS003G019082P04LogDown)) + ((q11EdgeS003G019082P04LogK : Rat) * L2.hi))) = q11EdgeS003G019082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G019082P04LogValue : QI := ⟨((543384361733 : Rat) / 549755813888), ((271692181605 : Rat) / 274877906944)⟩
theorem q11EdgeS003G019082P04LogValue_exact : logI q11EdgeS003G019082P04LogArgument = q11EdgeS003G019082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082P04LogArgument q11EdgeS003G019082P04LogK q11EdgeS003G019082P04LogPositive q11EdgeS003G019082P04LogValue q11EdgeS003G019082P04LogK_exact q11EdgeS003G019082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P04LogArgument = N3.frac (4351083641462917765209582991637745977486761) (1619333313675035703899554933184694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1619333313675035703899554933184694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619333313675035703899554933184694024999999 rfl
  have hInt7 : (0 : Int) * 1619333313675035703899554933184694025000000 < (4351083641462917765209582991637745977486761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4351083641462917765209582991637745977486760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P04LogPositive.lo = N3.frac (543384361733) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G019082P04LogPositive.hi = N3.frac (271692181605) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G019082P04LogValue.lo = N3.frac (543384361733) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G019082P04LogValue.hi = N3.frac (271692181605) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (543384361733 : Int) * 549755813888 = (543384361733 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G019082P04LogPositive.lo = q11EdgeS003G019082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271692181605 : Int) * 274877906944 = (271692181605 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G019082P04LogPositive.hi = q11EdgeS003G019082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082P04AtanMagnitude : Rat := ((2050218241888059010931 : Rat) / 384303008175000000000)
def q11EdgeS003G019082P04AtanReduced : Rat := ((384303008175000000000 : Rat) / 2050218241888059010931)
def q11EdgeS003G019082P04AtanRatio : Rat := ((-513006209188059010931 : Rat) / 8585175975727236043724)
def q11EdgeS003G019082P04AtanDown : Rat := ((-32850595825 : Rat) / 549755813888)
def q11EdgeS003G019082P04AtanUp : Rat := ((-65701191649 : Rat) / 1099511627776)
def q11EdgeS003G019082P04AtanIndex : Nat := 1
theorem q11EdgeS003G019082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082P04AtanArgument = q11EdgeS003G019082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082P04AtanArgument = N3.frac (2050218241888059010931) (384303008175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (0 : Int) * 384303008175000000000 ≤ (2050218241888059010931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2050218241888059010931 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082P04AtanMagnitude = N3.frac (2050218241888059010931) (384303008175000000000) := rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2050218241888059010931 : Int) * 384303008175000000000 = (2050218241888059010931 : Int) * 384303008175000000000 := rfl
  have hBridge11 : q11EdgeS003G019082P04AtanArgument = q11EdgeS003G019082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082P04AtanMagnitude = q11EdgeS003G019082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G019082P04AtanMagnitude = N3.frac (2050218241888059010931) (384303008175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt5 : (1 : Int) * 384303008175000000000 < (2050218241888059010931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1665915233713059010930 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (384303008175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2050218241888059010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2050218241888059010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 384303008175000000000 * (2050218241888059010931 : Int) = (384303008175000000000 : Int) * 1 * (2050218241888059010931 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082P04AtanMagnitude) = N3.frac (384303008175000000000) (2050218241888059010931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082P04AtanReduced = N3.frac (384303008175000000000) (2050218241888059010931) := rfl
  have hInt14 : (2050218241888059010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2050218241888059010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (384303008175000000000 : Int) * 2050218241888059010931 = (384303008175000000000 : Int) * 2050218241888059010931 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082P04AtanMagnitude) = q11EdgeS003G019082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082P04AtanIndex_exact : atIdx q11EdgeS003G019082P04AtanReduced = q11EdgeS003G019082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G019082P04AtanReduced = N3.frac (384303008175000000000) (2050218241888059010931) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2050218241888059010931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2050218241888059010930 rfl
  have hInt12 : (1 : Int) * 2050218241888059010931 ≤ (384303008175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1024205823511940989069 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2050218241888059010931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2050218241888059010930 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (384303008175000000000 : Int) * 8 < (3 : Int) * 2050218241888059010931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3076230660264177032792 rfl
  have hBridge25 : q11EdgeS003G019082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G019082P04AtanIndex]
theorem q11EdgeS003G019082P04AtanRatio_exact : (q11EdgeS003G019082P04AtanReduced - (q11EdgeS003G019082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082P04AtanReduced * ((q11EdgeS003G019082P04AtanIndex : Rat) / 4)) = q11EdgeS003G019082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G019082P04AtanReduced = N3.frac (384303008175000000000) (2050218241888059010931) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G019082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G019082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2050218241888059010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8200872967552236043724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((384303008175000000000 : Int) * 4 - (1 : Int) * 2050218241888059010931) * (8200872967552236043724 : Int) = (-513006209188059010931 : Int) * 2050218241888059010931 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082P04AtanReduced - ((q11EdgeS003G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-513006209188059010931) (8200872967552236043724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2050218241888059010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2050218241888059010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384303008175000000000 : Int) * (1 : Int) * (2050218241888059010931 : Int) = (96075752043750000000 : Int) * 2050218241888059010931 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082P04AtanReduced * ((q11EdgeS003G019082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (96075752043750000000) (2050218241888059010931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2050218241888059010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2050218241888059010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2050218241888059010931 + (96075752043750000000 : Int) * 1) * (2050218241888059010931 : Int) = (2146293993931809010931 : Int) * 1 * 2050218241888059010931 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082P04AtanReduced * ((q11EdgeS003G019082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2146293993931809010931) (2050218241888059010931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8200872967552236043724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2050218241888059010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8585175975727236043724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2146293993931809010931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-513006209188059010931 : Int) * 2050218241888059010931 * (8585175975727236043724 : Int) = (-513006209188059010931 : Int) * 8200872967552236043724 * (2146293993931809010931 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082P04AtanReduced - ((q11EdgeS003G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P04AtanReduced * ((q11EdgeS003G019082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-513006209188059010931) (8585175975727236043724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082P04AtanRatio = N3.frac (-513006209188059010931) (8585175975727236043724) := rfl
  have hInt35 : (8585175975727236043724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8585175975727236043724 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-513006209188059010931 : Int) * 8585175975727236043724 = (-513006209188059010931 : Int) * 8585175975727236043724 := rfl
  have hBridge38 : ((q11EdgeS003G019082P04AtanReduced - ((q11EdgeS003G019082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P04AtanReduced * ((q11EdgeS003G019082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082P04AtanDown_exact : rdn q11EdgeS003G019082P04AtanRatio = q11EdgeS003G019082P04AtanDown := by
  have hBridge1 : q11EdgeS003G019082P04AtanRatio = N3.frac (-513006209188059010931) (8585175975727236043724) := rfl
  have hInt2 : 0 < (8585175975727236043724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-65701191650 : Int) * 8585175975727236043724 ≤ (-513006209188059010931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6672953022809916485144 rfl
  have hInt4 : (-513006209188059010931 : Int) * 1099511627776 < ((-65701191650 : Int)+1) * 8585175975727236043724 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1912222952917319558579 rfl
  have hBridge5 : (rdn q11EdgeS003G019082P04AtanRatio) = N3.frac (-65701191650) 1099511627776 := root129_rdn_cert (-65701191650 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-65701191650 : Int) * 549755813888 = (-32850595825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082P04AtanRatio) = q11EdgeS003G019082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082P04AtanUp_exact : rup q11EdgeS003G019082P04AtanRatio = q11EdgeS003G019082P04AtanUp := by
  have hBridge1 : q11EdgeS003G019082P04AtanRatio = N3.frac (-513006209188059010931) (8585175975727236043724) := rfl
  have hInt2 : 0 < (8585175975727236043724 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-65701191649 : Int)-1) * 8585175975727236043724 < (-513006209188059010931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6672953022809916485143 rfl
  have hInt4 : (-513006209188059010931 : Int) * 1099511627776 ≤ (-65701191649 : Int) * 8585175975727236043724 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1912222952917319558580 rfl
  have hBridge5 : (rup q11EdgeS003G019082P04AtanRatio) = N3.frac (-65701191649) 1099511627776 := root129_rup_cert (-65701191649 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P04AtanUp = N3.frac (-65701191649) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-65701191649 : Int) * 1099511627776 = (-65701191649 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082P04AtanRatio) = q11EdgeS003G019082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082P04AtanH0 : Rat := ((1745482253314547024314054817303617208744116716595048814087918793195367232042905955846499072503291232527518670290754253857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G019082P04AtanH1 : Rat := ((1923275827605084343144298857144248691996592567339939997386845260017360996408383028421609112847551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G019082P04AtanH2 : Rat := ((19082981470946760140057295363787080305066584870724345599861111128450801637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G019082P04AtanH3 : Rat := ((9018000692379993731890220302818506701634148199039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G019082P04AtanH4 : Rat := ((3314833549125712663566359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G019082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P04AtanP1 : Rat := ((1079161646057507430625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G019082P04AtanP2 : Rat := ((1164589858321548942984318722077089187890625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G019082P04AtanP3 : Rat := ((1256780708488162125064522599086540896265587005343307707275390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G019082P04AtanP4 : Rat := ((1356269538105405439803709396275330177076000064805713306752478494452136084136962890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G019082P04AtanP5 : Rat := ((1463634067239484632287322346257161014810771880589007281398417668744276545839750025729358525180816650390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G019082P04AtanP6 : Rat := ((1579497749228006746553052775871476644924618876655633608725574713570195587357704804320330953530235594472341547071933746337890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G019082P04AtanH6_exact : hsum (-q11EdgeS003G019082P04AtanDown ^ 2) 6 0 = q11EdgeS003G019082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge8 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (-1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082P04AtanH5_exact : hsum (-q11EdgeS003G019082P04AtanDown ^ 2) 5 1 = q11EdgeS003G019082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge8 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (-1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1079161646057507430625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH6)) = q11EdgeS003G019082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P04AtanDown ^ 2) 5 0 q11EdgeS003G019082P04AtanH6 q11EdgeS003G019082P04AtanH5 q11EdgeS003G019082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_86badeb65781cea9 : q11EdgeS003G019082P04AtanH4 = N3.frac (3314833549125712663566359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanH4_exact : hsum (-q11EdgeS003G019082P04AtanDown ^ 2) 4 2 = q11EdgeS003G019082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge8 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (-1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P04AtanH4 = N3.frac (3314833549125712663566359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_86badeb65781cea9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1079161646057507430625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1079161646057507430625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH5) = N3.frac (-1079161646057507430625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1079161646057507430625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314833549125712663566359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH5)) = N3.frac (3314833549125712663566359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314833549125712663566359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314833549125712663566359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH5)) = q11EdgeS003G019082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P04AtanDown ^ 2) 4 1 q11EdgeS003G019082P04AtanH5 q11EdgeS003G019082P04AtanH4 q11EdgeS003G019082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b0462b9c3a0e6217 : q11EdgeS003G019082P04AtanH3 = N3.frac (9018000692379993731890220302818506701634148199039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanH3_exact : hsum (-q11EdgeS003G019082P04AtanDown ^ 2) 3 3 = q11EdgeS003G019082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge8 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (-1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P04AtanH3 = N3.frac (9018000692379993731890220302818506701634148199039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b0462b9c3a0e6217
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P04AtanH4 = N3.frac (3314833549125712663566359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_86badeb65781cea9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1079161646057507430625 : Int) * (3314833549125712663566359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3577241229281153499297085659070640355276344375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH4) = N3.frac (-3577241229281153499297085659070640355276344375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3577241229281153499297085659070640355276344375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9018000692379993731890220302818506701634148199039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH4)) = N3.frac (9018000692379993731890220302818506701634148199039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9018000692379993731890220302818506701634148199039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9018000692379993731890220302818506701634148199039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH4)) = q11EdgeS003G019082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P04AtanDown ^ 2) 3 2 q11EdgeS003G019082P04AtanH4 q11EdgeS003G019082P04AtanH3 q11EdgeS003G019082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_91742829eb2a0555 : q11EdgeS003G019082P04AtanH2 = N3.frac (19082981470946760140057295363787080305066584870724345599861111128450801637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanH2_exact : hsum (-q11EdgeS003G019082P04AtanDown ^ 2) 2 4 = q11EdgeS003G019082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge8 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (-1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P04AtanH2 = N3.frac (19082981470946760140057295363787080305066584870724345599861111128450801637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_91742829eb2a0555
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P04AtanH3 = N3.frac (9018000692379993731890220302818506701634148199039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b0462b9c3a0e6217
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1079161646057507430625 : Int) * (9018000692379993731890220302818506701634148199039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-9731880471336535742369577288966849825577840026393186209881203984169375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH3) = N3.frac (-9731880471336535742369577288966849825577840026393186209881203984169375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-9731880471336535742369577288966849825577840026393186209881203984169375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19082981470946760140057295363787080305066584870724345599861111128450801637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH3)) = N3.frac (19082981470946760140057295363787080305066584870724345599861111128450801637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19082981470946760140057295363787080305066584870724345599861111128450801637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19082981470946760140057295363787080305066584870724345599861111128450801637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH3)) = q11EdgeS003G019082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P04AtanDown ^ 2) 2 3 q11EdgeS003G019082P04AtanH3 q11EdgeS003G019082P04AtanH2 q11EdgeS003G019082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b6483346174f471e : q11EdgeS003G019082P04AtanH1 = N3.frac (1923275827605084343144298857144248691996592567339939997386845260017360996408383028421609112847551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanH1_exact : hsum (-q11EdgeS003G019082P04AtanDown ^ 2) 1 5 = q11EdgeS003G019082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge8 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (-1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P04AtanH1 = N3.frac (1923275827605084343144298857144248691996592567339939997386845260017360996408383028421609112847551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b6483346174f471e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P04AtanH2 = N3.frac (19082981470946760140057295363787080305066584870724345599861111128450801637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_91742829eb2a0555
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1079161646057507430625 : Int) * (19082981470946760140057295363787080305066584870724345599861111128450801637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-4118724339174364016834010532183098914441591505320900495055565790970084276491842888173082786625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH2) = N3.frac (-4118724339174364016834010532183098914441591505320900495055565790970084276491842888173082786625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-4118724339174364016834010532183098914441591505320900495055565790970084276491842888173082786625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1923275827605084343144298857144248691996592567339939997386845260017360996408383028421609112847551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH2)) = N3.frac (1923275827605084343144298857144248691996592567339939997386845260017360996408383028421609112847551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1923275827605084343144298857144248691996592567339939997386845260017360996408383028421609112847551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1923275827605084343144298857144248691996592567339939997386845260017360996408383028421609112847551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH2)) = q11EdgeS003G019082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P04AtanDown ^ 2) 1 4 q11EdgeS003G019082P04AtanH2 q11EdgeS003G019082P04AtanH1 q11EdgeS003G019082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cba67c93ce932d1e : q11EdgeS003G019082P04AtanH0 = N3.frac (1745482253314547024314054817303617208744116716595048814087918793195367232042905955846499072503291232527518670290754253857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanH0_exact : hsum (-q11EdgeS003G019082P04AtanDown ^ 2) 0 6 = q11EdgeS003G019082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge8 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (-1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P04AtanH0 = N3.frac (1745482253314547024314054817303617208744116716595048814087918793195367232042905955846499072503291232527518670290754253857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cba67c93ce932d1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P04AtanH1 = N3.frac (1923275827605084343144298857144248691996592567339939997386845260017360996408383028421609112847551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b6483346174f471e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1079161646057507430625 : Int) * (1923275827605084343144298857144248691996592567339939997386845260017360996408383028421609112847551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2075525507940917708945169217952350738779879528634676528923915869739019966538329190946464433364545973536894335333649375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH1) = N3.frac (-2075525507940917708945169217952350738779879528634676528923915869739019966538329190946464433364545973536894335333649375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2075525507940917708945169217952350738779879528634676528923915869739019966538329190946464433364545973536894335333649375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745482253314547024314054817303617208744116716595048814087918793195367232042905955846499072503291232527518670290754253857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH1)) = N3.frac (1745482253314547024314054817303617208744116716595048814087918793195367232042905955846499072503291232527518670290754253857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745482253314547024314054817303617208744116716595048814087918793195367232042905955846499072503291232527518670290754253857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745482253314547024314054817303617208744116716595048814087918793195367232042905955846499072503291232527518670290754253857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P04AtanDown ^ 2)) * q11EdgeS003G019082P04AtanH1)) = q11EdgeS003G019082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P04AtanDown ^ 2) 0 5 q11EdgeS003G019082P04AtanH1 q11EdgeS003G019082P04AtanH0 q11EdgeS003G019082P04AtanH1_exact hBridge33
theorem q11EdgeS003G019082P04AtanP0_exact : (q11EdgeS003G019082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G019082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d921ff7d969c860 : q11EdgeS003G019082P04AtanP1 = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanP1_exact : (q11EdgeS003G019082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G019082P04AtanP1 = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d921ff7d969c860
  have hBridge2 : q11EdgeS003G019082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge10 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1079161646057507430625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P04AtanP0 * (q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1079161646057507430625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1079161646057507430625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P04AtanP0 * (q11EdgeS003G019082P04AtanDown ^ 2)) = q11EdgeS003G019082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04AtanDown ^ 2) 0 q11EdgeS003G019082P04AtanP0 q11EdgeS003G019082P04AtanP1 q11EdgeS003G019082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_91d712c4735e1573 : q11EdgeS003G019082P04AtanP2 = N3.frac (1164589858321548942984318722077089187890625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanP2_exact : (q11EdgeS003G019082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G019082P04AtanP2 = N3.frac (1164589858321548942984318722077089187890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_91d712c4735e1573
  have hBridge2 : q11EdgeS003G019082P04AtanP1 = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d921ff7d969c860
  have hBridge3 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge10 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1079161646057507430625 : Int) * (1079161646057507430625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1164589858321548942984318722077089187890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P04AtanP1 * (q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (1164589858321548942984318722077089187890625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1164589858321548942984318722077089187890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1164589858321548942984318722077089187890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P04AtanP1 * (q11EdgeS003G019082P04AtanDown ^ 2)) = q11EdgeS003G019082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04AtanDown ^ 2) 1 q11EdgeS003G019082P04AtanP1 q11EdgeS003G019082P04AtanP2 q11EdgeS003G019082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_612fa79a78466517 : q11EdgeS003G019082P04AtanP3 = N3.frac (1256780708488162125064522599086540896265587005343307707275390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanP3_exact : (q11EdgeS003G019082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G019082P04AtanP3 = N3.frac (1256780708488162125064522599086540896265587005343307707275390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_612fa79a78466517
  have hBridge2 : q11EdgeS003G019082P04AtanP2 = N3.frac (1164589858321548942984318722077089187890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_91d712c4735e1573
  have hBridge3 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge10 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1164589858321548942984318722077089187890625 : Int) * (1079161646057507430625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1256780708488162125064522599086540896265587005343307707275390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P04AtanP2 * (q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (1256780708488162125064522599086540896265587005343307707275390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1256780708488162125064522599086540896265587005343307707275390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1256780708488162125064522599086540896265587005343307707275390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P04AtanP2 * (q11EdgeS003G019082P04AtanDown ^ 2)) = q11EdgeS003G019082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04AtanDown ^ 2) 2 q11EdgeS003G019082P04AtanP2 q11EdgeS003G019082P04AtanP3 q11EdgeS003G019082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8f569cceacefd257 : q11EdgeS003G019082P04AtanP4 = N3.frac (1356269538105405439803709396275330177076000064805713306752478494452136084136962890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanP4_exact : (q11EdgeS003G019082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G019082P04AtanP4 = N3.frac (1356269538105405439803709396275330177076000064805713306752478494452136084136962890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f569cceacefd257
  have hBridge2 : q11EdgeS003G019082P04AtanP3 = N3.frac (1256780708488162125064522599086540896265587005343307707275390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_612fa79a78466517
  have hBridge3 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge10 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1256780708488162125064522599086540896265587005343307707275390625 : Int) * (1079161646057507430625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1356269538105405439803709396275330177076000064805713306752478494452136084136962890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P04AtanP3 * (q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (1356269538105405439803709396275330177076000064805713306752478494452136084136962890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1356269538105405439803709396275330177076000064805713306752478494452136084136962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1356269538105405439803709396275330177076000064805713306752478494452136084136962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P04AtanP3 * (q11EdgeS003G019082P04AtanDown ^ 2)) = q11EdgeS003G019082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04AtanDown ^ 2) 3 q11EdgeS003G019082P04AtanP3 q11EdgeS003G019082P04AtanP4 q11EdgeS003G019082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cbb01348faa25f38 : q11EdgeS003G019082P04AtanP5 = N3.frac (1463634067239484632287322346257161014810771880589007281398417668744276545839750025729358525180816650390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanP5_exact : (q11EdgeS003G019082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G019082P04AtanP5 = N3.frac (1463634067239484632287322346257161014810771880589007281398417668744276545839750025729358525180816650390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cbb01348faa25f38
  have hBridge2 : q11EdgeS003G019082P04AtanP4 = N3.frac (1356269538105405439803709396275330177076000064805713306752478494452136084136962890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8f569cceacefd257
  have hBridge3 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge10 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1356269538105405439803709396275330177076000064805713306752478494452136084136962890625 : Int) * (1079161646057507430625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1463634067239484632287322346257161014810771880589007281398417668744276545839750025729358525180816650390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P04AtanP4 * (q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (1463634067239484632287322346257161014810771880589007281398417668744276545839750025729358525180816650390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1463634067239484632287322346257161014810771880589007281398417668744276545839750025729358525180816650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1463634067239484632287322346257161014810771880589007281398417668744276545839750025729358525180816650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P04AtanP4 * (q11EdgeS003G019082P04AtanDown ^ 2)) = q11EdgeS003G019082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04AtanDown ^ 2) 4 q11EdgeS003G019082P04AtanP4 q11EdgeS003G019082P04AtanP5 q11EdgeS003G019082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f47eb146603b69fc : q11EdgeS003G019082P04AtanP6 = N3.frac (1579497749228006746553052775871476644924618876655633608725574713570195587357704804320330953530235594472341547071933746337890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanP6_exact : (q11EdgeS003G019082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G019082P04AtanP6 = N3.frac (1579497749228006746553052775871476644924618876655633608725574713570195587357704804320330953530235594472341547071933746337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f47eb146603b69fc
  have hBridge2 : q11EdgeS003G019082P04AtanP5 = N3.frac (1463634067239484632287322346257161014810771880589007281398417668744276545839750025729358525180816650390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cbb01348faa25f38
  have hBridge3 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32850595825 : Int) * (-32850595825 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1079161646057507430625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P04AtanDown ^ 2) = (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanDown) := pow_two q11EdgeS003G019082P04AtanDown
  have hBridge10 : (q11EdgeS003G019082P04AtanDown ^ 2) = N3.frac (1079161646057507430625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1463634067239484632287322346257161014810771880589007281398417668744276545839750025729358525180816650390625 : Int) * (1079161646057507430625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1579497749228006746553052775871476644924618876655633608725574713570195587357704804320330953530235594472341547071933746337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P04AtanP5 * (q11EdgeS003G019082P04AtanDown ^ 2)) = N3.frac (1579497749228006746553052775871476644924618876655633608725574713570195587357704804320330953530235594472341547071933746337890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1579497749228006746553052775871476644924618876655633608725574713570195587357704804320330953530235594472341547071933746337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1579497749228006746553052775871476644924618876655633608725574713570195587357704804320330953530235594472341547071933746337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P04AtanP5 * (q11EdgeS003G019082P04AtanDown ^ 2)) = q11EdgeS003G019082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P04AtanDown ^ 2) 5 q11EdgeS003G019082P04AtanP5 q11EdgeS003G019082P04AtanP6 q11EdgeS003G019082P04AtanP5_exact hBridge19
def q11EdgeS003G019082P04AtanSeries : QI := ⟨((-225289889835189284132344418902517085007180262131507245450635869731620246958080454585550663899484507882109914445707914923928179343046890493960820257249813925 : Rat) / (9009 * 2 ^ 507)), ((-225289889831756127171208368525690092843802634337857371370802627414289907910099468034865034800920952047620291099454845465286795808825594694061220567024671323 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G019082P04AtanShifted : QI := ⟨((333516700957494120365692744528041350487433145932608194198520506481307340230197365031275972560479061850655196156260587992788818711314039743825514979643579678280276033377047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((333516700959131177178305985833097109794701540042430540559197792979704997407276307981568185455751718472166240035418928217958526056023161496520809114673345888617182369443049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G019082P04AtanPositive : QI := ⟨((2493799336450597451968784911123128287779692114001994088089213135569198463796910905471630782769332186738609739700647123345790157471776166556104163050684923660148066621297431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2493799336452234508790397778888919014770965887133642557729406940681122113005378694837687787343013569271053211638205143304777106679676569033812286245840996482428770779950313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G019082P04AtanValue : QI := ⟨((761687548847 : Rat) / 549755813888), ((47605471803 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_1aa467e9e4593f3a : q11EdgeS003G019082P04AtanSeries.lo = N3.frac (-225289889835189284132344418902517085007180262131507245450635869731620246958080454585550663899484507882109914445707914923928179343046890493960820257249813925) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e721ae39557d0ef0 : q11EdgeS003G019082P04AtanSeries.hi = N3.frac (-225289889831756127171208368525690092843802634337857371370802627414289907910099468034865034800920952047620291099454845465286795808825594694061220567024671323) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanSeries_exact : atser q11EdgeS003G019082P04AtanRatio = q11EdgeS003G019082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082P04AtanRatio q11EdgeS003G019082P04AtanDown q11EdgeS003G019082P04AtanUp q11EdgeS003G019082P04AtanH0 q11EdgeS003G019082P04AtanP6 q11EdgeS003G019082P04AtanSeries
    q11EdgeS003G019082P04AtanDown_exact q11EdgeS003G019082P04AtanUp_exact q11EdgeS003G019082P04AtanH0_exact q11EdgeS003G019082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P04AtanDown = N3.frac (-32850595825) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G019082P04AtanUp = N3.frac (-65701191649) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082P04AtanH0 = N3.frac (1745482253314547024314054817303617208744116716595048814087918793195367232042905955846499072503291232527518670290754253857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cba67c93ce932d1e
  have hBridge7 : q11EdgeS003G019082P04AtanP6 = N3.frac (1579497749228006746553052775871476644924618876655633608725574713570195587357704804320330953530235594472341547071933746337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f47eb146603b69fc
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-32850595825 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32850595824 rfl
  have hBridge11 : q11EdgeS003G019082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-32850595825 : Int) * (1745482253314547024314054817303617208744116716595048814087918793195367232042905955846499072503291232527518670290754253857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-57340132023346450888697462670135345234967634103490018787747786290682769202290492613998636772042991262027609027863003227855754347025 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanH0) = N3.frac (-57340132023346450888697462670135345234967634103490018787747786290682769202290492613998636772042991262027609027863003227855754347025) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G019082P04AtanDown) = N3.frac (32850595825) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32850595825) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32850595825 : Int) * (1579497749228006746553052775871476644924618876655633608725574713570195587357704804320330953530235594472341547071933746337890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (51887442166386455401387548660048191408345692309179747389530048256334638006486440226387905984658626431039496304215307702124118804931640625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G019082P04AtanDown) * q11EdgeS003G019082P04AtanP6) = N3.frac (51887442166386455401387548660048191408345692309179747389530048256334638006486440226387905984658626431039496304215307702124118804931640625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (51887442166386455401387548660048191408345692309179747389530048256334638006486440226387905984658626431039496304215307702124118804931640625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (51887442166386455401387548660048191408345692309179747389530048256334638006486440226387905984658626431039496304215307702124118804931640625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G019082P04AtanDown) * q11EdgeS003G019082P04AtanP6) / (13 : Rat)) = N3.frac (51887442166386455401387548660048191408345692309179747389530048256334638006486440226387905984658626431039496304215307702124118804931640625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-57340132023346450888697462670135345234967634103490018787747786290682769202290492613998636772042991262027609027863003227855754347025 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (51887442166386455401387548660048191408345692309179747389530048256334638006486440226387905984658626431039496304215307702124118804931640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-225289889835189284132344418902517085007180262131507245450635869731620246958080454585550663899484507882109914445707914923928179343046890493960820257249813925 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanH0) - (((-q11EdgeS003G019082P04AtanDown) * q11EdgeS003G019082P04AtanP6) / (13 : Rat))) = N3.frac (-225289889835189284132344418902517085007180262131507245450635869731620246958080454585550663899484507882109914445707914923928179343046890493960820257249813925) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-57340132023346450888697462670135345234967634103490018787747786290682769202290492613998636772042991262027609027863003227855754347025 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (51887442166386455401387548660048191408345692309179747389530048256334638006486440226387905984658626431039496304215307702124118804931640625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-225289889835189212216349576290889898684037819304713953483506329208490365069433571305742386909278354108472219708851681503186301700630415349932156621995907675 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanH0) + (((-q11EdgeS003G019082P04AtanDown) * q11EdgeS003G019082P04AtanP6) / (13 : Rat))) = N3.frac (-225289889835189212216349576290889898684037819304713953483506329208490365069433571305742386909278354108472219708851681503186301700630415349932156621995907675) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-65701191649 : Int) * 549755813888 - (-32850595825 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G019082P04AtanUp - q11EdgeS003G019082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-225289889835189212216349576290889898684037819304713953483506329208490365069433571305742386909278354108472219708851681503186301700630415349932156621995907675 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-225289889831756127171208368525690092843802634337857371370802627414289907910099468034865034800920952047620291099454845465286795808825594694061220567024671323 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanH0) + (((-q11EdgeS003G019082P04AtanDown) * q11EdgeS003G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P04AtanUp - q11EdgeS003G019082P04AtanDown)) = N3.frac (-225289889831756127171208368525690092843802634337857371370802627414289907910099468034865034800920952047620291099454845465286795808825594694061220567024671323) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G019082P04AtanSeries.lo = N3.frac (-225289889835189284132344418902517085007180262131507245450635869731620246958080454585550663899484507882109914445707914923928179343046890493960820257249813925) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1aa467e9e4593f3a
  have hBridge53 : q11EdgeS003G019082P04AtanSeries.hi = N3.frac (-225289889831756127171208368525690092843802634337857371370802627414289907910099468034865034800920952047620291099454845465286795808825594694061220567024671323) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e721ae39557d0ef0
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-225289889835189284132344418902517085007180262131507245450635869731620246958080454585550663899484507882109914445707914923928179343046890493960820257249813925 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-225289889835189284132344418902517085007180262131507245450635869731620246958080454585550663899484507882109914445707914923928179343046890493960820257249813925 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanH0) - (((-q11EdgeS003G019082P04AtanDown) * q11EdgeS003G019082P04AtanP6) / (13 : Rat))) = q11EdgeS003G019082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-225289889831756127171208368525690092843802634337857371370802627414289907910099468034865034800920952047620291099454845465286795808825594694061220567024671323 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-225289889831756127171208368525690092843802634337857371370802627414289907910099468034865034800920952047620291099454845465286795808825594694061220567024671323 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G019082P04AtanDown * q11EdgeS003G019082P04AtanH0) + (((-q11EdgeS003G019082P04AtanDown) * q11EdgeS003G019082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P04AtanUp - q11EdgeS003G019082P04AtanDown)) = q11EdgeS003G019082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_eb10ebf4e7279661 : q11EdgeS003G019082P04AtanShifted.lo = N3.frac (333516700957494120365692744528041350487433145932608194198520506481307340230197365031275972560479061850655196156260587992788818711314039743825514979643579678280276033377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97e8594b6f566de9 : q11EdgeS003G019082P04AtanShifted.hi = N3.frac (333516700959131177178305985833097109794701540042430540559197792979704997407276307981568185455751718472166240035418928217958526056023161496520809114673345888617182369443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanShifted_exact : atanS q11EdgeS003G019082P04AtanReduced = q11EdgeS003G019082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082P04AtanReduced q11EdgeS003G019082P04AtanRatio q11EdgeS003G019082P04AtanIndex q11EdgeS003G019082P04AtanSeries q11EdgeS003G019082P04AtanShifted
    q11EdgeS003G019082P04AtanIndex_exact q11EdgeS003G019082P04AtanRatio_exact q11EdgeS003G019082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082P04AtanSeries.lo = N3.frac (-225289889835189284132344418902517085007180262131507245450635869731620246958080454585550663899484507882109914445707914923928179343046890493960820257249813925) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1aa467e9e4593f3a
  have hBridge9 : q11EdgeS003G019082P04AtanSeries.hi = N3.frac (-225289889831756127171208368525690092843802634337857371370802627414289907910099468034865034800920952047620291099454845465286795808825594694061220567024671323) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e721ae39557d0ef0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-225289889835189284132344418902517085007180262131507245450635869731620246958080454585550663899484507882109914445707914923928179343046890493960820257249813925 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (333516700957494120365692744528041350487433145932608194198520506481307340230197365031275972560479061850655196156260587992788818711314039743825514979643579678280276033377047 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G019082P04AtanSeries.lo) = N3.frac (333516700957494120365692744528041350487433145932608194198520506481307340230197365031275972560479061850655196156260587992788818711314039743825514979643579678280276033377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-225289889831756127171208368525690092843802634337857371370802627414289907910099468034865034800920952047620291099454845465286795808825594694061220567024671323 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (333516700959131177178305985833097109794701540042430540559197792979704997407276307981568185455751718472166240035418928217958526056023161496520809114673345888617182369443049 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G019082P04AtanSeries.hi) = N3.frac (333516700959131177178305985833097109794701540042430540559197792979704997407276307981568185455751718472166240035418928217958526056023161496520809114673345888617182369443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082P04AtanShifted.lo = N3.frac (333516700957494120365692744528041350487433145932608194198520506481307340230197365031275972560479061850655196156260587992788818711314039743825514979643579678280276033377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb10ebf4e7279661
  have hBridge21 : q11EdgeS003G019082P04AtanShifted.hi = N3.frac (333516700959131177178305985833097109794701540042430540559197792979704997407276307981568185455751718472166240035418928217958526056023161496520809114673345888617182369443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97e8594b6f566de9
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (333516700957494120365692744528041350487433145932608194198520506481307340230197365031275972560479061850655196156260587992788818711314039743825514979643579678280276033377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (333516700957494120365692744528041350487433145932608194198520506481307340230197365031275972560479061850655196156260587992788818711314039743825514979643579678280276033377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G019082P04AtanSeries.lo) = q11EdgeS003G019082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (333516700959131177178305985833097109794701540042430540559197792979704997407276307981568185455751718472166240035418928217958526056023161496520809114673345888617182369443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (333516700959131177178305985833097109794701540042430540559197792979704997407276307981568185455751718472166240035418928217958526056023161496520809114673345888617182369443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G019082P04AtanSeries.hi) = q11EdgeS003G019082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_88974d421e052d10 : q11EdgeS003G019082P04AtanPositive.lo = N3.frac (2493799336450597451968784911123128287779692114001994088089213135569198463796910905471630782769332186738609739700647123345790157471776166556104163050684923660148066621297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_305a80a2e5a135d5 : q11EdgeS003G019082P04AtanPositive.hi = N3.frac (2493799336452234508790397778888919014770965887133642557729406940681122113005378694837687787343013569271053211638205143304777106679676569033812286245840996482428770779950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G019082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P04AtanPositive_exact : atanP q11EdgeS003G019082P04AtanMagnitude = q11EdgeS003G019082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082P04AtanMagnitude q11EdgeS003G019082P04AtanReduced q11EdgeS003G019082P04AtanShifted q11EdgeS003G019082P04AtanPositive
    q11EdgeS003G019082P04AtanReduced_exact q11EdgeS003G019082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P04AtanMagnitude = N3.frac (2050218241888059010931) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (1 : Int) * 384303008175000000000 < (2050218241888059010931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1665915233713059010930 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082P04AtanShifted.lo = N3.frac (333516700957494120365692744528041350487433145932608194198520506481307340230197365031275972560479061850655196156260587992788818711314039743825514979643579678280276033377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb10ebf4e7279661
  have hBridge24 : q11EdgeS003G019082P04AtanShifted.hi = N3.frac (333516700959131177178305985833097109794701540042430540559197792979704997407276307981568185455751718472166240035418928217958526056023161496520809114673345888617182369443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97e8594b6f566de9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (333516700959131177178305985833097109794701540042430540559197792979704997407276307981568185455751718472166240035418928217958526056023161496520809114673345888617182369443049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2493799336450597451968784911123128287779692114001994088089213135569198463796910905471630782769332186738609739700647123345790157471776166556104163050684923660148066621297431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P04AtanShifted.hi) = N3.frac (2493799336450597451968784911123128287779692114001994088089213135569198463796910905471630782769332186738609739700647123345790157471776166556104163050684923660148066621297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (333516700957494120365692744528041350487433145932608194198520506481307340230197365031275972560479061850655196156260587992788818711314039743825514979643579678280276033377047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2493799336452234508790397778888919014770965887133642557729406940681122113005378694837687787343013569271053211638205143304777106679676569033812286245840996482428770779950313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P04AtanShifted.lo) = N3.frac (2493799336452234508790397778888919014770965887133642557729406940681122113005378694837687787343013569271053211638205143304777106679676569033812286245840996482428770779950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082P04AtanPositive.lo = N3.frac (2493799336450597451968784911123128287779692114001994088089213135569198463796910905471630782769332186738609739700647123345790157471776166556104163050684923660148066621297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88974d421e052d10
  have hBridge46 : q11EdgeS003G019082P04AtanPositive.hi = N3.frac (2493799336452234508790397778888919014770965887133642557729406940681122113005378694837687787343013569271053211638205143304777106679676569033812286245840996482428770779950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_305a80a2e5a135d5
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2493799336450597451968784911123128287779692114001994088089213135569198463796910905471630782769332186738609739700647123345790157471776166556104163050684923660148066621297431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2493799336450597451968784911123128287779692114001994088089213135569198463796910905471630782769332186738609739700647123345790157471776166556104163050684923660148066621297431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P04AtanShifted.hi) = q11EdgeS003G019082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2493799336452234508790397778888919014770965887133642557729406940681122113005378694837687787343013569271053211638205143304777106679676569033812286245840996482428770779950313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2493799336452234508790397778888919014770965887133642557729406940681122113005378694837687787343013569271053211638205143304777106679676569033812286245840996482428770779950313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P04AtanShifted.lo) = q11EdgeS003G019082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082P04AtanValue_exact : atanI q11EdgeS003G019082P04AtanArgument = q11EdgeS003G019082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082P04AtanArgument q11EdgeS003G019082P04AtanMagnitude q11EdgeS003G019082P04AtanPositive q11EdgeS003G019082P04AtanValue
    q11EdgeS003G019082P04AtanMagnitude_exact q11EdgeS003G019082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P04AtanArgument = N3.frac (2050218241888059010931) (384303008175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384303008175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384303008174999999999 rfl
  have hInt7 : (0 : Int) * 384303008175000000000 ≤ (2050218241888059010931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2050218241888059010931 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P04AtanPositive.lo = N3.frac (2493799336450597451968784911123128287779692114001994088089213135569198463796910905471630782769332186738609739700647123345790157471776166556104163050684923660148066621297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88974d421e052d10
  have hBridge10 : q11EdgeS003G019082P04AtanPositive.hi = N3.frac (2493799336452234508790397778888919014770965887133642557729406940681122113005378694837687787343013569271053211638205143304777106679676569033812286245840996482428770779950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_305a80a2e5a135d5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1523375097694 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2493799336450597451968784911123128287779692114001994088089213135569198463796910905471630782769332186738609739700647123345790157471776166556104163050684923660148066621297431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1177324489191235850644530214968202749057573379849583573160114252649902149807479732529715413007847749337398135422063584065074678167149300734134444740752551962030907857043456 rfl
  have hInt13 : (2493799336450597451968784911123128287779692114001994088089213135569198463796910905471630782769332186738609739700647123345790157471776166556104163050684923660148066621297431 : Int) * 1099511627776 < ((1523375097694 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 622600802955757686156545589397021906845730342855614833117655030503056185874265449656770198672088197426050237216192560937491133858112021654625119776623448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G019082P04AtanPositive.lo) = N3.frac (1523375097694) 1099511627776 := root129_rdn_cert (1523375097694 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1523375097696 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2493799336452234508790397778888919014770965887133642557729406940681122113005378694837687787343013569271053211638205143304777106679676569033812286245840996482428770779950313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1177362207737611408715456972544823336790411653453192861604826377329376862863374771958323638360966763343344918333044722581314233692290066469370627420827942237953751030693887 rfl
  have hInt17 : (2493799336452234508790397778888919014770965887133642557729406940681122113005378694837687787343013569271053211638205143304777106679676569033812286245840996482428770779950313 : Int) * 1099511627776 ≤ (1523375097696 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 622563084409382128085618831820401319112892069252005544672942905823581472818370410228161973318969183420103454305211422421251578332971255919388937096548057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G019082P04AtanPositive.hi) = N3.frac (1523375097696) 1099511627776 := root129_rup_cert (1523375097696 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082P04AtanValue.lo = N3.frac (761687548847) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G019082P04AtanValue.hi = N3.frac (47605471803) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1523375097694 : Int) * 549755813888 = (761687548847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082P04AtanPositive.lo) = q11EdgeS003G019082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1523375097696 : Int) * 34359738368 = (47605471803 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082P04AtanPositive.hi) = q11EdgeS003G019082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082P04 : EV := ⟨⟨((-217969128799 : Rat) / 549755813888), ((-27246140951 : Rat) / 68719476736)⟩, ⟨((543384361733 : Rat) / 1099511627776), ((271692181605 : Rat) / 549755813888)⟩, ⟨((761687548847 : Rat) / 549755813888), ((47605471803 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G019082P04AtU_exact : edge q11EdgeS003G019082P04U q11EdgeS003G019082Y = q11EdgeS003G019082P04 := by
  refine q11Edge082_exact q11EdgeS003G019082P04U q11EdgeS003G019082Y q11EdgeS003G019082P04LogArgument q11EdgeS003G019082P04AtanArgument q11EdgeS003G019082P04LogValue q11EdgeS003G019082P04AtanValue q11EdgeS003G019082P04
    q11EdgeS003G019082P04LogArgument_exact q11EdgeS003G019082P04AtanArgument_exact q11EdgeS003G019082P04LogValue_exact q11EdgeS003G019082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P04U = N3.frac (2050218241888059010931) (1272530280062142845000) := rfl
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
  have hInt18 : (0 : Int) * 1272530280062142845000 ≤ (2050218241888059010931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2050218241888059010931 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082P04LogValue.lo = N3.frac (543384361733) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G019082P04LogValue.hi = N3.frac (271692181605) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (543384361733 : Int) * (1099511627776 : Int) = (543384361733 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.lo) = N3.frac (543384361733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271692181605 : Int) * (549755813888 : Int) = (271692181605 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.hi) = N3.frac (271692181605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082P04AtanValue.lo = N3.frac (761687548847) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G019082P04AtanValue.hi = N3.frac (47605471803) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((543384361733 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-556127266043 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.lo) - (1 : Rat)) = N3.frac (-556127266043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2050218241888059010931 : Int) * (-556127266043 : Int) * (1399161839625375837940581662720000 : Int) = (-1140182265652692320196907682116033 : Int) * 1272530280062142845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1140182265652692320196907682116033) (1399161839625375837940581662720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (761687548847 : Int) * (2186190374414649746782158848 : Int) = (914746300972951102575703125 : Int) * 254506056012428569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082P04AtanValue.lo) = N3.frac (914746300972951102575703125) (2186190374414649746782158848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1399161839625375837940581662720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1140182265652692320196907682116033 : Int) * 2186190374414649746782158848 + (914746300972951102575703125 : Int) * 1399161839625375837940581662720000) * (1399161839625375837940581662720000 : Int) = (-554744633030003614548457682116033 : Int) * 1399161839625375837940581662720000 * 2186190374414649746782158848 := rfl
  have hBridge57 : ((q11EdgeS003G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P04AtanValue.lo)) = N3.frac (-554744633030003614548457682116033) (1399161839625375837940581662720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271692181605 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-278063632283 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.hi) - (1 : Rat)) = N3.frac (-278063632283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2050218241888059010931 : Int) * (-278063632283 : Int) * (699580919812687918970290831360000 : Int) = (-570091131312259988464122261485473 : Int) * 1272530280062142845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.hi) - (1 : Rat))) = N3.frac (-570091131312259988464122261485473) (699580919812687918970290831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (136636898400915609173884928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (47605471803 : Int) * (136636898400915609173884928 : Int) = (57171643810884503092265625 : Int) * 254506056012428569 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082P04AtanValue.hi) = N3.frac (57171643810884503092265625) (136636898400915609173884928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (136636898400915609173884928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-570091131312259988464122261485473 : Int) * 136636898400915609173884928 + (57171643810884503092265625 : Int) * 699580919812687918970290831360000) * (699580919812687918970290831360000 : Int) = (-277372315000531332631722261485473 : Int) * 699580919812687918970290831360000 * 136636898400915609173884928 := rfl
  have hBridge77 : ((q11EdgeS003G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P04AtanValue.hi)) = N3.frac (-277372315000531332631722261485473) (699580919812687918970290831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1399161839625375837940581662720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-435938257598 : Int) * 1399161839625375837940581662720000 ≤ (-554744633030003614548457682116033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1079606578368009407135105408827392 rfl
  have hInt80 : (-554744633030003614548457682116033 : Int) * 1099511627776 < ((-435938257598 : Int)+1) * 1399161839625375837940581662720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319555261257366430805476253892607 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P04AtanValue.lo))) = N3.frac (-435938257598) 1099511627776 := root129_rdn_cert (-435938257598 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (699580919812687918970290831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-435938255216 : Int)-1) * 699580919812687918970290831360000 < (-277372315000531332631722261485473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15530008047810621902457197821951 rfl
  have hInt84 : (-277372315000531332631722261485473 : Int) * 1099511627776 ≤ (-435938255216 : Int) * 699580919812687918970290831360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 684050911764877297067833633538048 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P04AtanValue.hi))) = N3.frac (-435938255216) 1099511627776 := root129_rup_cert (-435938255216 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082P04.g.lo = N3.frac (-217969128799) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-435938257598 : Int) * 549755813888 = (-217969128799 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P04AtanValue.lo))) = q11EdgeS003G019082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082P04.g.hi = N3.frac (-27246140951) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-435938255216 : Int) * 68719476736 = (-27246140951 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P04AtanValue.hi))) = q11EdgeS003G019082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082P04.l.lo = N3.frac (543384361733) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (543384361733 : Int) * 1099511627776 = (543384361733 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.lo) = q11EdgeS003G019082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082P04.l.hi = N3.frac (271692181605) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271692181605 : Int) * 549755813888 = (271692181605 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P04LogValue.hi) = q11EdgeS003G019082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082P04.a.lo = N3.frac (761687548847) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (761687548847 : Int) * 549755813888 = (761687548847 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G019082P04AtanValue.lo = q11EdgeS003G019082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082P04.a.hi = N3.frac (47605471803) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (47605471803 : Int) * 34359738368 = (47605471803 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G019082P04AtanValue.hi = q11EdgeS003G019082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082P04_exact : edge (q11EdgeS003G019082X - pinnedEdge 4) q11EdgeS003G019082Y = q11EdgeS003G019082P04 := by
  rw [q11EdgeS003G019082P04U_exact]
  exact q11EdgeS003G019082P04AtU_exact

end Li2Lean.P0.Q11Data
end
