/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G024.Coordinates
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
def q11EdgeS003G024082P06U : Rat := ((6900048841408396878801 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082P06LogArgument : Rat := ((50618694665752441339167003049896398683197601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082P06AtanArgument : Rat := ((6900048841408396878801 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082P06U_exact : q11EdgeS003G024082X - pinnedEdge 6 = q11EdgeS003G024082P06U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 32 - (32 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (6900048841408396878801 : Int) * 5114720186568947245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G024082X - pinnedEdge 6) = N3.frac (6900048841408396878801) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082P06U = N3.frac (6900048841408396878801) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6900048841408396878801 : Int) * 5114720186568947245000 = (6900048841408396878801 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X - pinnedEdge 6) = q11EdgeS003G024082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082P06LogArgument_exact : q11EdgeS003G024082P06U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082P06LogArgument := by
  have hBridge1 : q11EdgeS003G024082P06U = N3.frac (6900048841408396878801) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6900048841408396878801 : Int) * (6900048841408396878801 : Int) * (26160362586895886513864876107593090025000000 : Int) = (47610674013821360101644503049896398683197601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082P06U * q11EdgeS003G024082P06U) = N3.frac (47610674013821360101644503049896398683197601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06U ^ 2) = (q11EdgeS003G024082P06U * q11EdgeS003G024082P06U) := pow_two q11EdgeS003G024082P06U
  have hBridge8 : (q11EdgeS003G024082P06U ^ 2) = N3.frac (47610674013821360101644503049896398683197601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt10 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346872924970000000 : Int) * (346872924970000000 : Int) * (1046414503475835460554595044303723601 : Int) = (120320826077243249500900000000000000 : Int) * 1022944037313789449 * 1022944037313789449 := rfl
  have hBridge14 : (q11EdgeS003G024082Y * q11EdgeS003G024082Y) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G024082Y ^ 2) = (q11EdgeS003G024082Y * q11EdgeS003G024082Y) := pow_two q11EdgeS003G024082Y
  have hBridge16 : (q11EdgeS003G024082Y ^ 2) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := hBridge15.trans hBridge14
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((47610674013821360101644503049896398683197601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (50618694665752441339167003049896398683197601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082P06U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (50618694665752441339167003049896398683197601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082P06LogArgument = N3.frac (50618694665752441339167003049896398683197601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50618694665752441339167003049896398683197601 : Int) * 26160362586895886513864876107593090025000000 = (50618694665752441339167003049896398683197601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082P06U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082P06AtanArgument_exact : q11EdgeS003G024082P06U / q11EdgeS003G024082Y = q11EdgeS003G024082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G024082P06U = N3.frac (6900048841408396878801) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6900048841408396878801 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (6900048841408396878801 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082P06U / q11EdgeS003G024082Y) = N3.frac (6900048841408396878801) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082P06AtanArgument = N3.frac (6900048841408396878801) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6900048841408396878801 : Int) * 1734364624850000000000 = (6900048841408396878801 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082P06U / q11EdgeS003G024082Y) = q11EdgeS003G024082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082P06LogK : Int := 1
def q11EdgeS003G024082P06LogDown : Rat := ((1063743730289 : Rat) / 1099511627776)
def q11EdgeS003G024082P06LogUp : Rat := ((531871865145 : Rat) / 549755813888)
def q11EdgeS003G024082P06LogY : Rat := ((-35767897487 : Rat) / 2163255358065)
theorem q11EdgeS003G024082P06LogK_exact : logRed q11EdgeS003G024082P06LogArgument = q11EdgeS003G024082P06LogK := by
  have hBridge1 : q11EdgeS003G024082P06LogArgument = N3.frac (50618694665752441339167003049896398683197601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7733940803381409039215862809417651786562401 : Int) * 50618694665752441339167003049896398683197601 + (-14964700385516323562215813807223923816022176 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082P06LogArgument.num = (50618694665752441339167003049896398683197601 : Int) ∧ q11EdgeS003G024082P06LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (7733940803381409039215862809417651786562401) (-14964700385516323562215813807223923816022176) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 50618694665752441339167003049896398683197601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (50618694665752441339167003049896398683197601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 50618694665752441339167003049896398683197601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26160362586895886513864876107593090025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26160362586895886513864876107593090025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26160362586895886513864876107593090025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52320725173791773027729752215186180050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50618694665752441339167003049896398683197601 : Int) * 1 * (52320725173791773027729752215186180050000000 : Int) = (50618694665752441339167003049896398683197601 : Int) * 26160362586895886513864876107593090025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082P06LogArgument / pow2z (1 : Int)) = N3.frac (50618694665752441339167003049896398683197601) (52320725173791773027729752215186180050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (52320725173791773027729752215186180050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52320725173791773027729752215186180049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (50618694665752441339167003049896398683197601 : Int) * 3 ≤ (4 : Int) * 52320725173791773027729752215186180050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57426816697909768093417999711055524150407197 rfl
  have hBridge42 : (q11EdgeS003G024082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (52320725173791773027729752215186180050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52320725173791773027729752215186180049999999 rfl
  have hInt45 : (2 : Int) * 52320725173791773027729752215186180050000000 ≤ (50618694665752441339167003049896398683197601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47214633649673777962041504719316835949592803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G024082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G024082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 50618694665752441339167003049896398683197601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G024082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G024082P06LogDown_exact : rdn (q11EdgeS003G024082P06LogArgument / pow2z q11EdgeS003G024082P06LogK) = q11EdgeS003G024082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P06LogArgument = N3.frac (50618694665752441339167003049896398683197601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52320725173791773027729752215186180050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50618694665752441339167003049896398683197601 : Int) * 1 * (52320725173791773027729752215186180050000000 : Int) = (50618694665752441339167003049896398683197601 : Int) * 26160362586895886513864876107593090025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P06LogArgument / pow2z q11EdgeS003G024082P06LogK) = N3.frac (50618694665752441339167003049896398683197601) (52320725173791773027729752215186180050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52320725173791773027729752215186180050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1063743730289 : Int) * 52320725173791773027729752215186180050000000 ≤ (50618694665752441339167003049896398683197601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42946557617002368927337663295464681718165376 rfl
  have hInt18 : (50618694665752441339167003049896398683197601 : Int) * 1099511627776 < ((1063743730289 : Int)+1) * 52320725173791773027729752215186180050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9374167556789404100392088919721498331834623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082P06LogArgument / pow2z q11EdgeS003G024082P06LogK)) = N3.frac (1063743730289) 1099511627776 := root129_rdn_cert (1063743730289 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P06LogDown = N3.frac (1063743730289) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1063743730289 : Int) * 1099511627776 = (1063743730289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082P06LogArgument / pow2z q11EdgeS003G024082P06LogK)) = q11EdgeS003G024082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P06LogUp_exact : rup (q11EdgeS003G024082P06LogArgument / pow2z q11EdgeS003G024082P06LogK) = q11EdgeS003G024082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P06LogArgument = N3.frac (50618694665752441339167003049896398683197601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52320725173791773027729752215186180050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50618694665752441339167003049896398683197601 : Int) * 1 * (52320725173791773027729752215186180050000000 : Int) = (50618694665752441339167003049896398683197601 : Int) * 26160362586895886513864876107593090025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P06LogArgument / pow2z q11EdgeS003G024082P06LogK) = N3.frac (50618694665752441339167003049896398683197601) (52320725173791773027729752215186180050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52320725173791773027729752215186180050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1063743730290 : Int)-1) * 52320725173791773027729752215186180050000000 < (50618694665752441339167003049896398683197601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42946557617002368927337663295464681718165375 rfl
  have hInt18 : (50618694665752441339167003049896398683197601 : Int) * 1099511627776 ≤ (1063743730290 : Int) * 52320725173791773027729752215186180050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9374167556789404100392088919721498331834624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082P06LogArgument / pow2z q11EdgeS003G024082P06LogK)) = N3.frac (1063743730290) 1099511627776 := root129_rup_cert (1063743730290 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P06LogUp = N3.frac (531871865145) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1063743730290 : Int) * 549755813888 = (531871865145 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082P06LogArgument / pow2z q11EdgeS003G024082P06LogK)) = q11EdgeS003G024082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P06LogY_exact : logCoordinate q11EdgeS003G024082P06LogDown = q11EdgeS003G024082P06LogY := by
  have hBridge1 : q11EdgeS003G024082P06LogDown = N3.frac (1063743730289) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1063743730289 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-35767897487 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082P06LogDown - (1 : Rat)) = N3.frac (-35767897487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1063743730289 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2163255358065 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082P06LogDown + (1 : Rat)) = N3.frac (2163255358065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35767897487 : Int) * 1099511627776 * (2163255358065 : Int) = (-35767897487 : Int) * 1099511627776 * (2163255358065 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082P06LogDown - (1 : Rat)) / (q11EdgeS003G024082P06LogDown + (1 : Rat))) = N3.frac (-35767897487) (2163255358065) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082P06LogDown = ((q11EdgeS003G024082P06LogDown - (1 : Rat)) / (q11EdgeS003G024082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082P06LogDown = N3.frac (-35767897487) (2163255358065) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt23 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35767897487 : Int) * 2163255358065 = (-35767897487 : Int) * 2163255358065 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082P06LogDown = q11EdgeS003G024082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082P06LogH0 : Rat := ((2743264208992902015580851635854708979533323701072761380400898930365544305240239296411591368436425869732953646763006149131236 : Rat) / 2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875)
def q11EdgeS003G024082P06LogH1 : Rat := ((195417058061190065991841477407089921671156964817501340779825223681732681124379757938306063883648369 : Rat) / 586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875)
def q11EdgeS003G024082P06LogH2 : Rat := ((25055998579270583098160692769346418995428725594425219490168357212924902176 : Rat) / 125255528614479365863782731490131187615291047992719742747666426284193921875)
def q11EdgeS003G024082P06LogH3 : Rat := ((26771560292522761515370843527952810525192184683903 : Rat) / 187361074345967971771174814734615573834421102833125)
def q11EdgeS003G024082P06LogH4 : Rat := ((635653398377555676965716 : Rat) / 5719601242907360551776275)
def q11EdgeS003G024082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P06LogP1 : Rat := ((1279342490640540915169 : Rat) / 4679673744196931360544225)
def q11EdgeS003G024082P06LogP2 : Rat := ((1636717208358342519128667125625540054298561 : Rat) / 21899346352126126570656796527422599539088180850625)
def q11EdgeS003G024082P06LogP3 : Rat := ((2093921869815395069209645204177562549772404351137156215299771809 : Rat) / 102481796139119481161276780310107335321601766539497971338999803323431390625)
def q11EdgeS003G024082P06LogP4 : Rat := ((2678843220136325998960326662245917507162264493477600759739497830546096644213726670721 : Rat) / 479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625)
def q11EdgeS003G024082P06LogP5 : Rat := ((3427157957284734130782034907606456878705755452096018526025597527926388971003519998624994505385652857066849 : Rat) / 2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625)
def q11EdgeS003G024082P06LogP6 : Rat := ((4384508796891200296250558396408138856663393405795315885724812791036805687730214300157759950996047138552839276462149007471132481 : Rat) / 10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625)
theorem q11EdgeS003G024082P06LogH6_exact : hsum (q11EdgeS003G024082P06LogY ^ 2) 6 0 = q11EdgeS003G024082P06LogH6 := by
  have hBridge1 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt2 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge6 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge8 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082P06LogH5_exact : hsum (q11EdgeS003G024082P06LogY ^ 2) 5 1 = q11EdgeS003G024082P06LogH5 := by
  have hBridge1 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt2 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge6 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge8 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279342490640540915169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4679673744196931360544225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH6)) = q11EdgeS003G024082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 5 0 q11EdgeS003G024082P06LogH6 q11EdgeS003G024082P06LogH5 q11EdgeS003G024082P06LogH6_exact hBridge32
theorem q11EdgeS003G024082P06LogH4_exact : hsum (q11EdgeS003G024082P06LogY ^ 2) 4 2 = q11EdgeS003G024082P06LogH4 := by
  have hBridge1 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt2 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge6 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge8 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P06LogH4 = N3.frac (635653398377555676965716) (5719601242907360551776275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51476411186166244965986475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279342490640540915169 : Int) * (1 : Int) * (51476411186166244965986475 : Int) = (1279342490640540915169 : Int) * 4679673744196931360544225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH5) = N3.frac (1279342490640540915169) (51476411186166244965986475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51476411186166244965986475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5719601242907360551776275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51476411186166244965986475 + (1279342490640540915169 : Int) * 9) * (5719601242907360551776275 : Int) = (635653398377555676965716 : Int) * 9 * 51476411186166244965986475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH5)) = N3.frac (635653398377555676965716) (5719601242907360551776275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5719601242907360551776275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5719601242907360551776275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (635653398377555676965716 : Int) * 5719601242907360551776275 = (635653398377555676965716 : Int) * 5719601242907360551776275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH5)) = q11EdgeS003G024082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 4 1 q11EdgeS003G024082P06LogH5 q11EdgeS003G024082P06LogH4 q11EdgeS003G024082P06LogH5_exact hBridge32
theorem q11EdgeS003G024082P06LogH3_exact : hsum (q11EdgeS003G024082P06LogY ^ 2) 3 3 = q11EdgeS003G024082P06LogH3 := by
  have hBridge1 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt2 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge6 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge8 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P06LogH3 = N3.frac (26771560292522761515370843527952810525192184683903) (187361074345967971771174814734615573834421102833125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P06LogH4 = N3.frac (635653398377555676965716) (5719601242907360551776275) := rfl
  have hInt19 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5719601242907360551776275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26765867763709710253024973533516510547774443261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279342490640540915169 : Int) * (635653398377555676965716 : Int) * (26765867763709710253024973533516510547774443261875 : Int) = (813218401864466049409999205185711059677346004 : Int) * 4679673744196931360544225 * 5719601242907360551776275 := rfl
  have hBridge23 : ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH4) = N3.frac (813218401864466049409999205185711059677346004) (26765867763709710253024973533516510547774443261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26765867763709710253024973533516510547774443261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (187361074345967971771174814734615573834421102833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26765867763709710253024973533516510547774443261875 + (813218401864466049409999205185711059677346004 : Int) * 7) * (187361074345967971771174814734615573834421102833125 : Int) = (26771560292522761515370843527952810525192184683903 : Int) * 7 * 26765867763709710253024973533516510547774443261875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH4)) = N3.frac (26771560292522761515370843527952810525192184683903) (187361074345967971771174814734615573834421102833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187361074345967971771174814734615573834421102833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187361074345967971771174814734615573834421102833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26771560292522761515370843527952810525192184683903 : Int) * 187361074345967971771174814734615573834421102833125 = (26771560292522761515370843527952810525192184683903 : Int) * 187361074345967971771174814734615573834421102833125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH4)) = q11EdgeS003G024082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 3 2 q11EdgeS003G024082P06LogH4 q11EdgeS003G024082P06LogH3 q11EdgeS003G024082P06LogH4_exact hBridge32
theorem q11EdgeS003G024082P06LogH2_exact : hsum (q11EdgeS003G024082P06LogY ^ 2) 2 4 = q11EdgeS003G024082P06LogH2 := by
  have hBridge1 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt2 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge6 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge8 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P06LogH2 = N3.frac (25055998579270583098160692769346418995428725594425219490168357212924902176) (125255528614479365863782731490131187615291047992719742747666426284193921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P06LogH3 = N3.frac (26771560292522761515370843527952810525192184683903) (187361074345967971771174814734615573834421102833125) := rfl
  have hInt19 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187361074345967971771174814734615573834421102833125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125255528614479365863782731490131187615291047992719742747666426284193921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279342490640540915169 : Int) * (26771560292522761515370843527952810525192184683903 : Int) * (125255528614479365863782731490131187615291047992719742747666426284193921875 : Int) = (4892856374709925404146471320181472370515995881270940635071956086117801 : Int) * 4679673744196931360544225 * 187361074345967971771174814734615573834421102833125 := rfl
  have hBridge23 : ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH3) = N3.frac (4892856374709925404146471320181472370515995881270940635071956086117801) (125255528614479365863782731490131187615291047992719742747666426284193921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125255528614479365863782731490131187615291047992719742747666426284193921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125255528614479365863782731490131187615291047992719742747666426284193921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125255528614479365863782731490131187615291047992719742747666426284193921875 + (4892856374709925404146471320181472370515995881270940635071956086117801 : Int) * 5) * (125255528614479365863782731490131187615291047992719742747666426284193921875 : Int) = (25055998579270583098160692769346418995428725594425219490168357212924902176 : Int) * 5 * 125255528614479365863782731490131187615291047992719742747666426284193921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH3)) = N3.frac (25055998579270583098160692769346418995428725594425219490168357212924902176) (125255528614479365863782731490131187615291047992719742747666426284193921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125255528614479365863782731490131187615291047992719742747666426284193921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125255528614479365863782731490131187615291047992719742747666426284193921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25055998579270583098160692769346418995428725594425219490168357212924902176 : Int) * 125255528614479365863782731490131187615291047992719742747666426284193921875 = (25055998579270583098160692769346418995428725594425219490168357212924902176 : Int) * 125255528614479365863782731490131187615291047992719742747666426284193921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH3)) = q11EdgeS003G024082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 2 3 q11EdgeS003G024082P06LogH3 q11EdgeS003G024082P06LogH2 q11EdgeS003G024082P06LogH3_exact hBridge32
theorem q11EdgeS003G024082P06LogH1_exact : hsum (q11EdgeS003G024082P06LogY ^ 2) 1 5 = q11EdgeS003G024082P06LogH1 := by
  have hBridge1 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt2 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge6 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge8 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P06LogH1 = N3.frac (195417058061190065991841477407089921671156964817501340779825223681732681124379757938306063883648369) (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P06LogH2 = N3.frac (25055998579270583098160692769346418995428725594425219490168357212924902176) (125255528614479365863782731490131187615291047992719742747666426284193921875) := rfl
  have hInt19 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125255528614479365863782731490131187615291047992719742747666426284193921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279342490640540915169 : Int) * (25055998579270583098160692769346418995428725594425219490168357212924902176 : Int) * (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 : Int) = (32055203627889882424991958197836756857295280672823531941113020252758939659902477275084839507744 : Int) * 4679673744196931360544225 * 125255528614479365863782731490131187615291047992719742747666426284193921875 := rfl
  have hBridge23 : ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH2) = N3.frac (32055203627889882424991958197836756857295280672823531941113020252758939659902477275084839507744) (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 + (32055203627889882424991958197836756857295280672823531941113020252758939659902477275084839507744 : Int) * 3) * (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 : Int) = (195417058061190065991841477407089921671156964817501340779825223681732681124379757938306063883648369 : Int) * 3 * 586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH2)) = N3.frac (195417058061190065991841477407089921671156964817501340779825223681732681124379757938306063883648369) (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195417058061190065991841477407089921671156964817501340779825223681732681124379757938306063883648369 : Int) * 586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 = (195417058061190065991841477407089921671156964817501340779825223681732681124379757938306063883648369 : Int) * 586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH2)) = q11EdgeS003G024082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 1 4 q11EdgeS003G024082P06LogH2 q11EdgeS003G024082P06LogH1 q11EdgeS003G024082P06LogH2_exact hBridge32
theorem q11EdgeS003G024082P06LogH0_exact : hsum (q11EdgeS003G024082P06LogY ^ 2) 0 6 = q11EdgeS003G024082P06LogH0 := by
  have hBridge1 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt2 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge6 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge8 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P06LogH0 = N3.frac (2743264208992902015580851635854708979533323701072761380400898930365544305240239296411591368436425869732953646763006149131236) (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P06LogH1 = N3.frac (195417058061190065991841477407089921671156964817501340779825223681732681124379757938306063883648369) (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875) := rfl
  have hInt19 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1279342490640540915169 : Int) * (195417058061190065991841477407089921671156964817501340779825223681732681124379757938306063883648369 : Int) * (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 : Int) = (250005345773650092599415089062930807670593328146783969006850787320788644693007182381416008218307033482553114613854209361 : Int) * 4679673744196931360544225 * 586155008572686528328249456346676254742899008610485551743652331984439766554159566383092937132421875 := rfl
  have hBridge23 : ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH1) = N3.frac (250005345773650092599415089062930807670593328146783969006850787320788644693007182381416008218307033482553114613854209361) (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 + (250005345773650092599415089062930807670593328146783969006850787320788644693007182381416008218307033482553114613854209361 : Int) * 1) * (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 : Int) = (2743264208992902015580851635854708979533323701072761380400898930365544305240239296411591368436425869732953646763006149131236 : Int) * 1 * 2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH1)) = N3.frac (2743264208992902015580851635854708979533323701072761380400898930365544305240239296411591368436425869732953646763006149131236) (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2743264208992902015580851635854708979533323701072761380400898930365544305240239296411591368436425869732953646763006149131236 : Int) * 2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 = (2743264208992902015580851635854708979533323701072761380400898930365544305240239296411591368436425869732953646763006149131236 : Int) * 2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P06LogY ^ 2) * q11EdgeS003G024082P06LogH1)) = q11EdgeS003G024082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 0 5 q11EdgeS003G024082P06LogH1 q11EdgeS003G024082P06LogH0 q11EdgeS003G024082P06LogH1_exact hBridge32
theorem q11EdgeS003G024082P06LogP0_exact : (q11EdgeS003G024082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P06LogP0 := by
  have hBridge1 : q11EdgeS003G024082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082P06LogP1_exact : (q11EdgeS003G024082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P06LogP1 := by
  have hBridge1 : q11EdgeS003G024082P06LogP1 = N3.frac (1279342490640540915169) (4679673744196931360544225) := rfl
  have hBridge2 : q11EdgeS003G024082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt4 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge8 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge10 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1279342490640540915169 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 1 * 4679673744196931360544225 := rfl
  have hBridge15 : (q11EdgeS003G024082P06LogP0 * (q11EdgeS003G024082P06LogY ^ 2)) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1279342490640540915169 : Int) * 4679673744196931360544225 = (1279342490640540915169 : Int) * 4679673744196931360544225 := rfl
  have hBridge19 : (q11EdgeS003G024082P06LogP0 * (q11EdgeS003G024082P06LogY ^ 2)) = q11EdgeS003G024082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 0 q11EdgeS003G024082P06LogP0 q11EdgeS003G024082P06LogP1 q11EdgeS003G024082P06LogP0_exact hBridge19
theorem q11EdgeS003G024082P06LogP2_exact : (q11EdgeS003G024082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P06LogP2 := by
  have hBridge1 : q11EdgeS003G024082P06LogP2 = N3.frac (1636717208358342519128667125625540054298561) (21899346352126126570656796527422599539088180850625) := rfl
  have hBridge2 : q11EdgeS003G024082P06LogP1 = N3.frac (1279342490640540915169) (4679673744196931360544225) := rfl
  have hBridge3 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt4 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge8 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge10 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge9.trans hBridge8
  have hInt11 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21899346352126126570656796527422599539088180850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1279342490640540915169 : Int) * (1279342490640540915169 : Int) * (21899346352126126570656796527422599539088180850625 : Int) = (1636717208358342519128667125625540054298561 : Int) * 4679673744196931360544225 * 4679673744196931360544225 := rfl
  have hBridge15 : (q11EdgeS003G024082P06LogP1 * (q11EdgeS003G024082P06LogY ^ 2)) = N3.frac (1636717208358342519128667125625540054298561) (21899346352126126570656796527422599539088180850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21899346352126126570656796527422599539088180850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21899346352126126570656796527422599539088180850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1636717208358342519128667125625540054298561 : Int) * 21899346352126126570656796527422599539088180850625 = (1636717208358342519128667125625540054298561 : Int) * 21899346352126126570656796527422599539088180850625 := rfl
  have hBridge19 : (q11EdgeS003G024082P06LogP1 * (q11EdgeS003G024082P06LogY ^ 2)) = q11EdgeS003G024082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 1 q11EdgeS003G024082P06LogP1 q11EdgeS003G024082P06LogP2 q11EdgeS003G024082P06LogP1_exact hBridge19
theorem q11EdgeS003G024082P06LogP3_exact : (q11EdgeS003G024082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P06LogP3 := by
  have hBridge1 : q11EdgeS003G024082P06LogP3 = N3.frac (2093921869815395069209645204177562549772404351137156215299771809) (102481796139119481161276780310107335321601766539497971338999803323431390625) := rfl
  have hBridge2 : q11EdgeS003G024082P06LogP2 = N3.frac (1636717208358342519128667125625540054298561) (21899346352126126570656796527422599539088180850625) := rfl
  have hBridge3 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt4 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge8 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge10 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge9.trans hBridge8
  have hInt11 : (21899346352126126570656796527422599539088180850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102481796139119481161276780310107335321601766539497971338999803323431390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1636717208358342519128667125625540054298561 : Int) * (1279342490640540915169 : Int) * (102481796139119481161276780310107335321601766539497971338999803323431390625 : Int) = (2093921869815395069209645204177562549772404351137156215299771809 : Int) * 21899346352126126570656796527422599539088180850625 * 4679673744196931360544225 := rfl
  have hBridge15 : (q11EdgeS003G024082P06LogP2 * (q11EdgeS003G024082P06LogY ^ 2)) = N3.frac (2093921869815395069209645204177562549772404351137156215299771809) (102481796139119481161276780310107335321601766539497971338999803323431390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102481796139119481161276780310107335321601766539497971338999803323431390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102481796139119481161276780310107335321601766539497971338999803323431390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2093921869815395069209645204177562549772404351137156215299771809 : Int) * 102481796139119481161276780310107335321601766539497971338999803323431390625 = (2093921869815395069209645204177562549772404351137156215299771809 : Int) * 102481796139119481161276780310107335321601766539497971338999803323431390625 := rfl
  have hBridge19 : (q11EdgeS003G024082P06LogP2 * (q11EdgeS003G024082P06LogY ^ 2)) = q11EdgeS003G024082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 2 q11EdgeS003G024082P06LogP2 q11EdgeS003G024082P06LogP3 q11EdgeS003G024082P06LogP2_exact hBridge19
theorem q11EdgeS003G024082P06LogP4_exact : (q11EdgeS003G024082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P06LogP4 := by
  have hBridge1 : q11EdgeS003G024082P06LogP4 = N3.frac (2678843220136325998960326662245917507162264493477600759739497830546096644213726670721) (479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625) := rfl
  have hBridge2 : q11EdgeS003G024082P06LogP3 = N3.frac (2093921869815395069209645204177562549772404351137156215299771809) (102481796139119481161276780310107335321601766539497971338999803323431390625) := rfl
  have hBridge3 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt4 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge8 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge10 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge9.trans hBridge8
  have hInt11 : (102481796139119481161276780310107335321601766539497971338999803323431390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2093921869815395069209645204177562549772404351137156215299771809 : Int) * (1279342490640540915169 : Int) * (479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625 : Int) = (2678843220136325998960326662245917507162264493477600759739497830546096644213726670721 : Int) * 102481796139119481161276780310107335321601766539497971338999803323431390625 * 4679673744196931360544225 := rfl
  have hBridge15 : (q11EdgeS003G024082P06LogP3 * (q11EdgeS003G024082P06LogY ^ 2)) = N3.frac (2678843220136325998960326662245917507162264493477600759739497830546096644213726670721) (479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2678843220136325998960326662245917507162264493477600759739497830546096644213726670721 : Int) * 479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625 = (2678843220136325998960326662245917507162264493477600759739497830546096644213726670721 : Int) * 479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625 := rfl
  have hBridge19 : (q11EdgeS003G024082P06LogP3 * (q11EdgeS003G024082P06LogY ^ 2)) = q11EdgeS003G024082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 3 q11EdgeS003G024082P06LogP3 q11EdgeS003G024082P06LogP4 q11EdgeS003G024082P06LogP3_exact hBridge19
theorem q11EdgeS003G024082P06LogP5_exact : (q11EdgeS003G024082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P06LogP5 := by
  have hBridge1 : q11EdgeS003G024082P06LogP5 = N3.frac (3427157957284734130782034907606456878705755452096018526025597527926388971003519998624994505385652857066849) (2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625) := rfl
  have hBridge2 : q11EdgeS003G024082P06LogP4 = N3.frac (2678843220136325998960326662245917507162264493477600759739497830546096644213726670721) (479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625) := rfl
  have hBridge3 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt4 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge8 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge10 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge9.trans hBridge8
  have hInt11 : (479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2678843220136325998960326662245917507162264493477600759739497830546096644213726670721 : Int) * (1279342490640540915169 : Int) * (2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625 : Int) = (3427157957284734130782034907606456878705755452096018526025597527926388971003519998624994505385652857066849 : Int) * 479581370650379886814022282465462390244190097954033633244806453441814354453403281586166948562890625 * 4679673744196931360544225 := rfl
  have hBridge15 : (q11EdgeS003G024082P06LogP4 * (q11EdgeS003G024082P06LogY ^ 2)) = N3.frac (3427157957284734130782034907606456878705755452096018526025597527926388971003519998624994505385652857066849) (2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3427157957284734130782034907606456878705755452096018526025597527926388971003519998624994505385652857066849 : Int) * 2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625 = (3427157957284734130782034907606456878705755452096018526025597527926388971003519998624994505385652857066849 : Int) * 2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625 := rfl
  have hBridge19 : (q11EdgeS003G024082P06LogP4 * (q11EdgeS003G024082P06LogY ^ 2)) = q11EdgeS003G024082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 4 q11EdgeS003G024082P06LogP4 q11EdgeS003G024082P06LogP5 q11EdgeS003G024082P06LogP4_exact hBridge19
theorem q11EdgeS003G024082P06LogP6_exact : (q11EdgeS003G024082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P06LogP6 := by
  have hBridge1 : q11EdgeS003G024082P06LogP6 = N3.frac (4384508796891200296250558396408138856663393405795315885724812791036805687730214300157759950996047138552839276462149007471132481) (10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625) := rfl
  have hBridge2 : q11EdgeS003G024082P06LogP5 = N3.frac (3427157957284734130782034907606456878705755452096018526025597527926388971003519998624994505385652857066849) (2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625) := rfl
  have hBridge3 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hInt4 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge8 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge10 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge9.trans hBridge8
  have hInt11 : (2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3427157957284734130782034907606456878705755452096018526025597527926388971003519998624994505385652857066849 : Int) * (1279342490640540915169 : Int) * (10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625 : Int) = (4384508796891200296250558396408138856663393405795315885724812791036805687730214300157759950996047138552839276462149007471132481 : Int) * 2244284348438559571763115453353710403502807088154684669807911701473091968123628782096626324713988005845021803894139150390625 * 4679673744196931360544225 := rfl
  have hBridge15 : (q11EdgeS003G024082P06LogP5 * (q11EdgeS003G024082P06LogY ^ 2)) = N3.frac (4384508796891200296250558396408138856663393405795315885724812791036805687730214300157759950996047138552839276462149007471132481) (10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4384508796891200296250558396408138856663393405795315885724812791036805687730214300157759950996047138552839276462149007471132481 : Int) * 10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625 = (4384508796891200296250558396408138856663393405795315885724812791036805687730214300157759950996047138552839276462149007471132481 : Int) * 10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625 := rfl
  have hBridge19 : (q11EdgeS003G024082P06LogP5 * (q11EdgeS003G024082P06LogY ^ 2)) = q11EdgeS003G024082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06LogY ^ 2) 5 q11EdgeS003G024082P06LogP5 q11EdgeS003G024082P06LogP6 q11EdgeS003G024082P06LogP5_exact hBridge19
def q11EdgeS003G024082P06LogPositive : QI := ⟨((725760776529 : Rat) / 1099511627776), ((725760776531 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P06LogPositive_exact : logPos q11EdgeS003G024082P06LogArgument q11EdgeS003G024082P06LogK = q11EdgeS003G024082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082P06LogArgument q11EdgeS003G024082P06LogK q11EdgeS003G024082P06LogDown q11EdgeS003G024082P06LogUp q11EdgeS003G024082P06LogY q11EdgeS003G024082P06LogH0 q11EdgeS003G024082P06LogP6 q11EdgeS003G024082P06LogPositive
    q11EdgeS003G024082P06LogDown_exact q11EdgeS003G024082P06LogUp_exact q11EdgeS003G024082P06LogY_exact q11EdgeS003G024082P06LogH0_exact q11EdgeS003G024082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P06LogDown = N3.frac (1063743730289) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082P06LogUp = N3.frac (531871865145) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G024082P06LogY = N3.frac (-35767897487) (2163255358065) := rfl
  have hBridge7 : q11EdgeS003G024082P06LogH0 = N3.frac (2743264208992902015580851635854708979533323701072761380400898930365544305240239296411591368436425869732953646763006149131236) (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875) := rfl
  have hBridge8 : q11EdgeS003G024082P06LogP6 = N3.frac (4384508796891200296250558396408138856663393405795315885724812791036805687730214300157759950996047138552839276462149007471132481) (10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1063743730289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1063743730288 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2163255358065 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163255358064 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35767897487 : Int) * 1 < (0 : Int) * 2163255358065 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35767897486 rfl
  have hBridge16 : q11EdgeS003G024082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G024082P06LogY) = N3.frac (35767897487) (2163255358065) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35767897487) (2163255358065))
  have hInt18 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35767897487 : Int) * (2743264208992902015580851635854708979533323701072761380400898930365544305240239296411591368436425869732953646763006149131236 : Int) * (5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875 : Int) = (-98120793007014262803931578071407484406166303240357960982191963903962740146789516061398807024768127985283102103142013326076683357603932 : Int) * 2163255358065 * 2743014203647128365488252220765646048725653107744614596431892079578223516595546289229209952428207562699471093648392294921875 := rfl
  have hBridge22 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0) = N3.frac (-98120793007014262803931578071407484406166303240357960982191963903962740146789516061398807024768127985283102103142013326076683357603932) (5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-98120793007014262803931578071407484406166303240357960982191963903962740146789516061398807024768127985283102103142013326076683357603932 : Int) * (5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875 : Int) = (-196241586014028525607863156142814968812332606480715921964383927807925480293579032122797614049536255970566204206284026652153366715207864 : Int) * 1 * 5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0)) = N3.frac (-196241586014028525607863156142814968812332606480715921964383927807925480293579032122797614049536255970566204206284026652153366715207864) (5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22719629504615771960414355287250354718611748333966664842590577813258105058694345892399700930193337948113838889726042652963846513150973912736197181478336181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35767897487 : Int) * (4384508796891200296250558396408138856663393405795315885724812791036805687730214300157759950996047138552839276462149007471132481 : Int) * (22719629504615771960414355287250354718611748333966664842590577813258105058694345892399700930193337948113838889726042652963846513150973912736197181478336181640625 : Int) = (156824661178054156488674003189233419637597642204038650305387710602070818282672838800584205854780757593977640773285397734946263692203975247 : Int) * 2163255358065 * 10502518539900044595345850237137318327260476219143950867933651042801400860282651308002135823288782127958130799373138153117008266389958191621337890625 := rfl
  have hBridge32 : ((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) = N3.frac (156824661178054156488674003189233419637597642204038650305387710602070818282672838800584205854780757593977640773285397734946263692203975247) (22719629504615771960414355287250354718611748333966664842590577813258105058694345892399700930193337948113838889726042652963846513150973912736197181478336181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2163255358065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35767897487 : Int) * (-35767897487 : Int) * (4679673744196931360544225 : Int) = (1279342490640540915169 : Int) * 2163255358065 * 2163255358065 := rfl
  have hBridge37 : (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) = N3.frac (1279342490640540915169) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G024082P06LogY ^ 2) = (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogY) := pow_two q11EdgeS003G024082P06LogY
  have hBridge39 : (q11EdgeS003G024082P06LogY ^ 2) = N3.frac (1279342490640540915169) (4679673744196931360544225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4679673744196931360544225 - (1279342490640540915169 : Int) * 1) * (4679673744196931360544225 : Int) = (4678394401706290819629056 : Int) * 1 * 4679673744196931360544225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2)) = N3.frac (4678394401706290819629056) (4679673744196931360544225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22719629504615771960414355287250354718611748333966664842590577813258105058694345892399700930193337948113838889726042652963846513150973912736197181478336181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4679673744196931360544225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (22713418347816025134108857134890953184386438764040151253710494363447747621821959596741656488856258876932361039521437537128895483975381257413466678886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4678394401706290819629056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (156824661178054156488674003189233419637597642204038650305387710602070818282672838800584205854780757593977640773285397734946263692203975247 : Int) * 4679673744196931360544225 * (22713418347816025134108857134890953184386438764040151253710494363447747621821959596741656488856258876932361039521437537128895483975381257413466678886400000000000 : Int) = (156824661178054156488674003189233419637597642204038650305387710602070818282672838800584205854780757593977640773285397734946263692203975247 : Int) * 22719629504615771960414355287250354718611748333966664842590577813258105058694345892399700930193337948113838889726042652963846513150973912736197181478336181640625 * (4678394401706290819629056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2))) = N3.frac (156824661178054156488674003189233419637597642204038650305387710602070818282672838800584205854780757593977640773285397734946263692203975247) (22713418347816025134108857134890953184386438764040151253710494363447747621821959596741656488856258876932361039521437537128895483975381257413466678886400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22713418347816025134108857134890953184386438764040151253710494363447747621821959596741656488856258876932361039521437537128895483975381257413466678886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11356709173908012567054428567445476592193219382020075626855247181723873810910979798370828244428129438466180519760718768564447741987690628706733339443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (156824661178054156488674003189233419637597642204038650305387710602070818282672838800584205854780757593977640773285397734946263692203975247 : Int) * (11356709173908012567054428567445476592193219382020075626855247181723873810910979798370828244428129438466180519760718768564447741987690628706733339443200000000000 : Int) = (156824661178054156488674003189233419637597642204038650305387710602070818282672838800584205854780757593977640773285397734946263692203975247 : Int) * 1 * 22713418347816025134108857134890953184386438764040151253710494363447747621821959596741656488856258876932361039521437537128895483975381257413466678886400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2)))) = N3.frac (156824661178054156488674003189233419637597642204038650305387710602070818282672838800584205854780757593977640773285397734946263692203975247) (11356709173908012567054428567445476592193219382020075626855247181723873810910979798370828244428129438466180519760718768564447741987690628706733339443200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G024082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G024082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G024082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((531871865145 : Int) * 1099511627776 - (1063743730289 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G024082P06LogUp - q11EdgeS003G024082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1063743730289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1063743730289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1063743730289 : Int) = (1 : Int) * 1099511627776 * (1063743730289 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G024082P06LogUp - q11EdgeS003G024082P06LogDown) / q11EdgeS003G024082P06LogDown) = N3.frac (1) (1063743730289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11356709173908012567054428567445476592193219382020075626855247181723873810910979798370828244428129438466180519760718768564447741987690628706733339443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24984760182597627647519742848380048502825082640444166379081543799792522384004155556415822137741884764625597143473581290841785032372919383154813346775040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-196241586014028525607863156142814968812332606480715921964383927807925480293579032122797614049536255970566204206284026652153366715207864 : Int) * 11356709173908012567054428567445476592193219382020075626855247181723873810910979798370828244428129438466180519760718768564447741987690628706733339443200000000000 - (156824661178054156488674003189233419637597642204038650305387710602070818282672838800584205854780757593977640773285397734946263692203975247 : Int) * 5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875) * (24984760182597627647519742848380048502825082640444166379081543799792522384004155556415822137741884764625597143473581290841785032372919383154813346775040000000000 : Int) = (-826285983650995133060684604375375377604953187879869049191548965856345221806527887516986906996896419493039360988403104009917203555616527859439040625105021432289 : Int) * 5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875 * 11356709173908012567054428567445476592193219382020075626855247181723873810910979798370828244428129438466180519760718768564447741987690628706733339443200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2))))) = N3.frac (-826285983650995133060684604375375377604953187879869049191548965856345221806527887516986906996896419493039360988403104009917203555616527859439040625105021432289) (24984760182597627647519742848380048502825082640444166379081543799792522384004155556415822137741884764625597143473581290841785032372919383154813346775040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G024082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24984760182597627647519742848380048502825082640444166379081543799792522384004155556415822137741884764625597143473581290841785032372919383154813346775040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-826285983650995133060684604375375377604953187879869049191548965856345221806527887516986906996896419493039360988403104009917203555616527859439040625105021432289 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 24984760182597627647519742848380048502825082640444166379081543799792522384004155556415822137741884764625597143473581290841785032372919383154813346775040000000000) * (1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000 : Int) = (805265141302877676594815877793213819933784865905020377033776279807801260400473217353909984844312495089085698878681805707936119915302091762027003898954823536510844330691 : Int) * 24984760182597627647519742848380048502825082640444166379081543799792522384004155556415822137741884764625597143473581290841785032372919383154813346775040000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2))))) + ((q11EdgeS003G024082P06LogK : Rat) * L2.lo)) = N3.frac (805265141302877676594815877793213819933784865905020377033776279807801260400473217353909984844312495089085698878681805707936119915302091762027003898954823536510844330691) (1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11356709173908012567054428567445476592193219382020075626855247181723873810910979798370828244428129438466180519760718768564447741987690628706733339443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-196241586014028525607863156142814968812332606480715921964383927807925480293579032122797614049536255970566204206284026652153366715207864 : Int) * 11356709173908012567054428567445476592193219382020075626855247181723873810910979798370828244428129438466180519760718768564447741987690628706733339443200000000000 + (156824661178054156488674003189233419637597642204038650305387710602070818282672838800584205854780757593977640773285397734946263692203975247 : Int) * 5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875) * (124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000 : Int) = (-4131429918254975665299972879330959696582015111329182110725717681153237258725920907951688976982263295011583952413210343382518509681070360547026385324296619706011 : Int) * 5933840173288049501193307246383419071587065150545056273379698171993427387569501957690816628497143767253585278676470021162807784326171875 * 11356709173908012567054428567445476592193219382020075626855247181723873810910979798370828244428129438466180519760718768564447741987690628706733339443200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2))))) = N3.frac (-4131429918254975665299972879330959696582015111329182110725717681153237258725920907951688976982263295011583952413210343382518509681070360547026385324296619706011) (124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1063743730289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4131429918254975665299972879330959696582015111329182110725717681153237258725920907951688976982263295011583952413210343382518509681070360547026385324296619706011 : Int) * 1063743730289 + (1 : Int) * 124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000) * (124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000 : Int) = (-4131429918137537792477870705349627570693672382265675090568835249451319075633919738641452535117246822491722741795416059557385779235979449352435068127496619706011 : Int) * 124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000 * 1063743730289 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2))))) + ((q11EdgeS003G024082P06LogUp - q11EdgeS003G024082P06LogDown) / q11EdgeS003G024082P06LogDown)) = N3.frac (-4131429918137537792477870705349627570693672382265675090568835249451319075633919738641452535117246822491722741795416059557385779235979449352435068127496619706011) (124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G024082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4131429918137537792477870705349627570693672382265675090568835249451319075633919738641452535117246822491722741795416059557385779235979449352435068127496619706011 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000) * (1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000 : Int) = (805265141304024530822847871127591138835822876367672431700798105911635516897486180419754170506297417479276647841917244031327997105335989187798186127078779438573423107389 : Int) * 124923800912988138237598714241900242514125413202220831895407718998962611920020777782079110688709423823127985717367906454208925161864596915774066733875200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2))))) + ((q11EdgeS003G024082P06LogUp - q11EdgeS003G024082P06LogDown) / q11EdgeS003G024082P06LogDown)) + ((q11EdgeS003G024082P06LogK : Rat) * L2.hi)) = N3.frac (805265141304024530822847871127591138835822876367672431700798105911635516897486180419754170506297417479276647841917244031327997105335989187798186127078779438573423107389) (1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (725760776529 : Int) * 1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000 ≤ (805265141302877676594815877793213819933784865905020377033776279807801260400473217353909984844312495089085698878681805707936119915302091762027003898954823536510844330691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 857152677676946028107564409108903501174601212158585879750511155487825945908503742987261384517219937023798125516517246791356867698668954302531286723875417514202644873216 rfl
  have hInt115 : (805265141302877676594815877793213819933784865905020377033776279807801260400473217353909984844312495089085698878681805707936119915302091762027003898954823536510844330691 : Int) * 1099511627776 < ((725760776529 : Int)+1) * 1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362806315613953759368985534659653554627404776144351931728079850361418311122949165040854930802208029998936110004653714675527167085164999953074833724124582485797355126783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2))))) + ((q11EdgeS003G024082P06LogK : Rat) * L2.lo))) = N3.frac (725760776529) 1099511627776 := root129_rdn_cert (725760776529 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((725760776531 : Int)-1) * 1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000 < (805265141304024530822847871127591138835822876367672431700798105911635516897486180419754170506297417479276647841917244031327997105335989187798186127078779438573423107389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898173243471291120718202230694812412987674704703753753818731505580008391176358879753347209605670880030200260476801472074928276141923703803418486853143844097651443236863 rfl
  have hInt119 : (805265141304024530822847871127591138835822876367672431700798105911635516897486180419754170506297417479276647841917244031327997105335989187798186127078779438573423107389 : Int) * 1099511627776 ≤ (725760776531 : Int) * 1219958993290899787476549943768557055802005988302937811478591005849244257031452908028116315319427967022734235521170961466884034783833954255606120448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321785749819608666758347713073744642814331283599184057659859500269235865855094028274769105713757086992533975044369489391955758641910250452187633594856155902348556763136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2))))) + ((q11EdgeS003G024082P06LogUp - q11EdgeS003G024082P06LogDown) / q11EdgeS003G024082P06LogDown)) + ((q11EdgeS003G024082P06LogK : Rat) * L2.hi))) = N3.frac (725760776531) 1099511627776 := root129_rup_cert (725760776531 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G024082P06LogPositive.lo = N3.frac (725760776529) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G024082P06LogPositive.hi = N3.frac (725760776531) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (725760776529 : Int) * 1099511627776 = (725760776529 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2))))) + ((q11EdgeS003G024082P06LogK : Rat) * L2.lo))) = q11EdgeS003G024082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (725760776531 : Int) * 1099511627776 = (725760776531 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G024082P06LogY * q11EdgeS003G024082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P06LogY) * q11EdgeS003G024082P06LogP6) / ((1 : Rat) - (q11EdgeS003G024082P06LogY ^ 2))))) + ((q11EdgeS003G024082P06LogUp - q11EdgeS003G024082P06LogDown) / q11EdgeS003G024082P06LogDown)) + ((q11EdgeS003G024082P06LogK : Rat) * L2.hi))) = q11EdgeS003G024082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G024082P06LogValue : QI := ⟨((725760776529 : Rat) / 1099511627776), ((725760776531 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G024082P06LogValue_exact : logI q11EdgeS003G024082P06LogArgument = q11EdgeS003G024082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082P06LogArgument q11EdgeS003G024082P06LogK q11EdgeS003G024082P06LogPositive q11EdgeS003G024082P06LogValue q11EdgeS003G024082P06LogK_exact q11EdgeS003G024082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P06LogArgument = N3.frac (50618694665752441339167003049896398683197601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (50618694665752441339167003049896398683197601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50618694665752441339167003049896398683197600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P06LogPositive.lo = N3.frac (725760776529) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G024082P06LogPositive.hi = N3.frac (725760776531) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G024082P06LogValue.lo = N3.frac (725760776529) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G024082P06LogValue.hi = N3.frac (725760776531) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (725760776529 : Int) * 1099511627776 = (725760776529 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G024082P06LogPositive.lo = q11EdgeS003G024082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (725760776531 : Int) * 1099511627776 = (725760776531 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G024082P06LogPositive.hi = q11EdgeS003G024082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082P06AtanMagnitude : Rat := ((6900048841408396878801 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082P06AtanReduced : Rat := ((1734364624850000000000 : Rat) / 6900048841408396878801)
def q11EdgeS003G024082P06AtanRatio : Rat := ((37409657991603121199 : Rat) / 29334559990483587515204)
def q11EdgeS003G024082P06AtanDown : Rat := ((1402180703 : Rat) / 1099511627776)
def q11EdgeS003G024082P06AtanUp : Rat := ((43818147 : Rat) / 34359738368)
def q11EdgeS003G024082P06AtanIndex : Nat := 1
theorem q11EdgeS003G024082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082P06AtanArgument = q11EdgeS003G024082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082P06AtanArgument = N3.frac (6900048841408396878801) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (6900048841408396878801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6900048841408396878801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082P06AtanMagnitude = N3.frac (6900048841408396878801) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6900048841408396878801 : Int) * 1734364624850000000000 = (6900048841408396878801 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082P06AtanArgument = q11EdgeS003G024082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082P06AtanMagnitude = q11EdgeS003G024082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G024082P06AtanMagnitude = N3.frac (6900048841408396878801) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (6900048841408396878801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5165684216558396878800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6900048841408396878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6900048841408396878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (6900048841408396878801 : Int) = (1734364624850000000000 : Int) * 1 * (6900048841408396878801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082P06AtanMagnitude) = N3.frac (1734364624850000000000) (6900048841408396878801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082P06AtanReduced = N3.frac (1734364624850000000000) (6900048841408396878801) := rfl
  have hInt14 : (6900048841408396878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6900048841408396878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 6900048841408396878801 = (1734364624850000000000 : Int) * 6900048841408396878801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082P06AtanMagnitude) = q11EdgeS003G024082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082P06AtanIndex_exact : atIdx q11EdgeS003G024082P06AtanReduced = q11EdgeS003G024082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G024082P06AtanReduced = N3.frac (1734364624850000000000) (6900048841408396878801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6900048841408396878801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6900048841408396878800 rfl
  have hInt12 : (1 : Int) * 6900048841408396878801 ≤ (1734364624850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6974868157391603121199 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6900048841408396878801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6900048841408396878800 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1734364624850000000000 : Int) * 8 < (3 : Int) * 6900048841408396878801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6825229525425190636402 rfl
  have hBridge25 : q11EdgeS003G024082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G024082P06AtanIndex]
theorem q11EdgeS003G024082P06AtanRatio_exact : (q11EdgeS003G024082P06AtanReduced - (q11EdgeS003G024082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082P06AtanReduced * ((q11EdgeS003G024082P06AtanIndex : Rat) / 4)) = q11EdgeS003G024082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G024082P06AtanReduced = N3.frac (1734364624850000000000) (6900048841408396878801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G024082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G024082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6900048841408396878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27600195365633587515204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 4 - (1 : Int) * 6900048841408396878801) * (27600195365633587515204 : Int) = (37409657991603121199 : Int) * 6900048841408396878801 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082P06AtanReduced - ((q11EdgeS003G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (37409657991603121199) (27600195365633587515204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6900048841408396878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6900048841408396878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (1 : Int) * (6900048841408396878801 : Int) = (433591156212500000000 : Int) * 6900048841408396878801 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082P06AtanReduced * ((q11EdgeS003G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (433591156212500000000) (6900048841408396878801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6900048841408396878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6900048841408396878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6900048841408396878801 + (433591156212500000000 : Int) * 1) * (6900048841408396878801 : Int) = (7333639997620896878801 : Int) * 1 * 6900048841408396878801 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082P06AtanReduced * ((q11EdgeS003G024082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7333639997620896878801) (6900048841408396878801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27600195365633587515204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6900048841408396878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29334559990483587515204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7333639997620896878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37409657991603121199 : Int) * 6900048841408396878801 * (29334559990483587515204 : Int) = (37409657991603121199 : Int) * 27600195365633587515204 * (7333639997620896878801 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P06AtanReduced - ((q11EdgeS003G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P06AtanReduced * ((q11EdgeS003G024082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37409657991603121199) (29334559990483587515204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082P06AtanRatio = N3.frac (37409657991603121199) (29334559990483587515204) := rfl
  have hInt35 : (29334559990483587515204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29334559990483587515204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37409657991603121199 : Int) * 29334559990483587515204 = (37409657991603121199 : Int) * 29334559990483587515204 := rfl
  have hBridge38 : ((q11EdgeS003G024082P06AtanReduced - ((q11EdgeS003G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P06AtanReduced * ((q11EdgeS003G024082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082P06AtanDown_exact : rdn q11EdgeS003G024082P06AtanRatio = q11EdgeS003G024082P06AtanDown := by
  have hBridge1 : q11EdgeS003G024082P06AtanRatio = N3.frac (37409657991603121199) (29334559990483587515204) := rfl
  have hInt2 : 0 < (29334559990483587515204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1402180703 : Int) * 29334559990483587515204 ≤ (37409657991603121199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3239044677243934915012 rfl
  have hInt4 : (37409657991603121199 : Int) * 1099511627776 < ((1402180703 : Int)+1) * 29334559990483587515204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26095515313239652600191 rfl
  have hBridge5 : (rdn q11EdgeS003G024082P06AtanRatio) = N3.frac (1402180703) 1099511627776 := root129_rdn_cert (1402180703 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1402180703 : Int) * 1099511627776 = (1402180703 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082P06AtanRatio) = q11EdgeS003G024082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082P06AtanUp_exact : rup q11EdgeS003G024082P06AtanRatio = q11EdgeS003G024082P06AtanUp := by
  have hBridge1 : q11EdgeS003G024082P06AtanRatio = N3.frac (37409657991603121199) (29334559990483587515204) := rfl
  have hInt2 : 0 < (29334559990483587515204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1402180704 : Int)-1) * 29334559990483587515204 < (37409657991603121199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3239044677243934915011 rfl
  have hInt4 : (37409657991603121199 : Int) * 1099511627776 ≤ (1402180704 : Int) * 29334559990483587515204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26095515313239652600192 rfl
  have hBridge5 : (rup q11EdgeS003G024082P06AtanRatio) = N3.frac (1402180704) 1099511627776 := root129_rup_cert (1402180704 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P06AtanUp = N3.frac (43818147) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1402180704 : Int) * 34359738368 = (43818147 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082P06AtanRatio) = q11EdgeS003G024082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082P06AtanH0 : Rat := ((116201181520167095212994837530590050173209901959061210702405843649788821423265890211919119682526551047301841230098643473049 : Rat) / (45 * 2 ^ 400))
def q11EdgeS003G024082P06AtanH1 : Rat := ((32039774274497316421493817339815406375980102554718857488706594086052678201291357310195988524222119 : Rat) / (45 * 2 ^ 320))
def q11EdgeS003G024082P06AtanH2 : Rat := ((15901605110695697193820727835529008648430186694343857200127925678210002969 : Rat) / (45 * 2 ^ 240))
def q11EdgeS003G024082P06AtanH3 : Rat := ((13153498097826137443801915841413931792391794989469 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G024082P06AtanH4 : Rat := ((1208924210978582375600005 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G024082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P06AtanP1 : Rat := ((1966110723865574209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G024082P06AtanP2 : Rat := ((3865591378499212197483504925285975681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G024082P06AtanP3 : Rat := ((7600180663349608948286387854188007194183339861874811329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G024082P06AtanP4 : Rat := ((14942796705527439617018552690928313474840999394776959239469239940123413761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G024082P06AtanP5 : Rat := ((29379192847280671840389909209870758630965376041797029205957942700065350679871390431557290049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G024082P06AtanP6 : Rat := ((57762746115553301905878170327757425904401522571732213585144101123115003112326871151441676548685465399346746241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G024082P06AtanH6_exact : hsum (-q11EdgeS003G024082P06AtanDown ^ 2) 6 0 = q11EdgeS003G024082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge8 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (-1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082P06AtanH5_exact : hsum (-q11EdgeS003G024082P06AtanDown ^ 2) 5 1 = q11EdgeS003G024082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge8 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (-1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1966110723865574209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH6)) = q11EdgeS003G024082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P06AtanDown ^ 2) 5 0 q11EdgeS003G024082P06AtanH6 q11EdgeS003G024082P06AtanH5 q11EdgeS003G024082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9c0705946dec7af6 : q11EdgeS003G024082P06AtanH4 = N3.frac (1208924210978582375600005) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanH4_exact : hsum (-q11EdgeS003G024082P06AtanDown ^ 2) 4 2 = q11EdgeS003G024082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge8 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (-1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P06AtanH4 = N3.frac (1208924210978582375600005) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c0705946dec7af6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1966110723865574209 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-178737338533234019 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH5) = N3.frac (-178737338533234019) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-178737338533234019 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208924210978582375600005 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH5)) = N3.frac (1208924210978582375600005) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208924210978582375600005 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208924210978582375600005 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH5)) = q11EdgeS003G024082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P06AtanDown ^ 2) 4 1 q11EdgeS003G024082P06AtanH5 q11EdgeS003G024082P06AtanH4 q11EdgeS003G024082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_17bfa1af5e04d724 : q11EdgeS003G024082P06AtanH3 = N3.frac (13153498097826137443801915841413931792391794989469) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanH3_exact : hsum (-q11EdgeS003G024082P06AtanDown ^ 2) 3 3 = q11EdgeS003G024082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge8 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (-1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P06AtanH3 = N3.frac (13153498097826137443801915841413931792391794989469) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17bfa1af5e04d724
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P06AtanH4 = N3.frac (1208924210978582375600005) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c0705946dec7af6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1966110723865574209 : Int) * (1208924210978582375600005 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2376878855545718749664718945054930228271045 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH4) = N3.frac (-2376878855545718749664718945054930228271045) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2376878855545718749664718945054930228271045 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13153498097826137443801915841413931792391794989469 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH4)) = N3.frac (13153498097826137443801915841413931792391794989469) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13153498097826137443801915841413931792391794989469 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13153498097826137443801915841413931792391794989469 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH4)) = q11EdgeS003G024082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P06AtanDown ^ 2) 3 2 q11EdgeS003G024082P06AtanH4 q11EdgeS003G024082P06AtanH3 q11EdgeS003G024082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5170b4065778c00 : q11EdgeS003G024082P06AtanH2 = N3.frac (15901605110695697193820727835529008648430186694343857200127925678210002969) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanH2_exact : hsum (-q11EdgeS003G024082P06AtanDown ^ 2) 2 4 = q11EdgeS003G024082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge8 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (-1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P06AtanH2 = N3.frac (15901605110695697193820727835529008648430186694343857200127925678210002969) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5170b4065778c00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P06AtanH3 = N3.frac (13153498097826137443801915841413931792391794989469) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_17bfa1af5e04d724
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1966110723865574209 : Int) * (13153498097826137443801915841413931792391794989469 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-3694461952354485789934231451598803433675507342684593306026684715003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH3) = N3.frac (-3694461952354485789934231451598803433675507342684593306026684715003) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-3694461952354485789934231451598803433675507342684593306026684715003 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15901605110695697193820727835529008648430186694343857200127925678210002969 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH3)) = N3.frac (15901605110695697193820727835529008648430186694343857200127925678210002969) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15901605110695697193820727835529008648430186694343857200127925678210002969 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15901605110695697193820727835529008648430186694343857200127925678210002969 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH3)) = q11EdgeS003G024082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P06AtanDown ^ 2) 2 3 q11EdgeS003G024082P06AtanH3 q11EdgeS003G024082P06AtanH2 q11EdgeS003G024082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_afd9885d8fa53651 : q11EdgeS003G024082P06AtanH1 = N3.frac (32039774274497316421493817339815406375980102554718857488706594086052678201291357310195988524222119) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanH1_exact : hsum (-q11EdgeS003G024082P06AtanDown ^ 2) 1 5 = q11EdgeS003G024082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge8 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (-1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P06AtanH1 = N3.frac (32039774274497316421493817339815406375980102554718857488706594086052678201291357310195988524222119) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afd9885d8fa53651
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P06AtanH2 = N3.frac (15901605110695697193820727835529008648430186694343857200127925678210002969) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5170b4065778c00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1966110723865574209 : Int) * (15901605110695697193820727835529008648430186694343857200127925678210002969 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-31264316334814431508252727875343060465280630934060499030031280617685418250940148442779826521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH2) = N3.frac (-31264316334814431508252727875343060465280630934060499030031280617685418250940148442779826521) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-31264316334814431508252727875343060465280630934060499030031280617685418250940148442779826521 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32039774274497316421493817339815406375980102554718857488706594086052678201291357310195988524222119 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH2)) = N3.frac (32039774274497316421493817339815406375980102554718857488706594086052678201291357310195988524222119) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32039774274497316421493817339815406375980102554718857488706594086052678201291357310195988524222119 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32039774274497316421493817339815406375980102554718857488706594086052678201291357310195988524222119 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH2)) = q11EdgeS003G024082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P06AtanDown ^ 2) 1 4 q11EdgeS003G024082P06AtanH2 q11EdgeS003G024082P06AtanH1 q11EdgeS003G024082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_45220138c2845640 : q11EdgeS003G024082P06AtanH0 = N3.frac (116201181520167095212994837530590050173209901959061210702405843649788821423265890211919119682526551047301841230098643473049) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanH0_exact : hsum (-q11EdgeS003G024082P06AtanDown ^ 2) 0 6 = q11EdgeS003G024082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge8 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (-1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P06AtanH0 = N3.frac (116201181520167095212994837530590050173209901959061210702405843649788821423265890211919119682526551047301841230098643473049) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_45220138c2845640
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P06AtanH1 = N3.frac (32039774274497316421493817339815406375980102554718857488706594086052678201291357310195988524222119) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_afd9885d8fa53651
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1966110723865574209 : Int) * (32039774274497316421493817339815406375980102554718857488706594086052678201291357310195988524222119 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-62993743791321521525209545484171626858718253847374973827394540321567491963546414921215079651367313801508674993728871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH1) = N3.frac (-62993743791321521525209545484171626858718253847374973827394540321567491963546414921215079651367313801508674993728871) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-62993743791321521525209545484171626858718253847374973827394540321567491963546414921215079651367313801508674993728871 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116201181520167095212994837530590050173209901959061210702405843649788821423265890211919119682526551047301841230098643473049 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH1)) = N3.frac (116201181520167095212994837530590050173209901959061210702405843649788821423265890211919119682526551047301841230098643473049) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116201181520167095212994837530590050173209901959061210702405843649788821423265890211919119682526551047301841230098643473049 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116201181520167095212994837530590050173209901959061210702405843649788821423265890211919119682526551047301841230098643473049 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P06AtanDown ^ 2)) * q11EdgeS003G024082P06AtanH1)) = q11EdgeS003G024082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P06AtanDown ^ 2) 0 5 q11EdgeS003G024082P06AtanH1 q11EdgeS003G024082P06AtanH0 q11EdgeS003G024082P06AtanH1_exact hBridge33
theorem q11EdgeS003G024082P06AtanP0_exact : (q11EdgeS003G024082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G024082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4bbe4b1474b3efa2 : q11EdgeS003G024082P06AtanP1 = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanP1_exact : (q11EdgeS003G024082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G024082P06AtanP1 = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bbe4b1474b3efa2
  have hBridge2 : q11EdgeS003G024082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge10 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1966110723865574209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P06AtanP0 * (q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1966110723865574209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1966110723865574209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P06AtanP0 * (q11EdgeS003G024082P06AtanDown ^ 2)) = q11EdgeS003G024082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06AtanDown ^ 2) 0 q11EdgeS003G024082P06AtanP0 q11EdgeS003G024082P06AtanP1 q11EdgeS003G024082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_efcbc7787d0f54aa : q11EdgeS003G024082P06AtanP2 = N3.frac (3865591378499212197483504925285975681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanP2_exact : (q11EdgeS003G024082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G024082P06AtanP2 = N3.frac (3865591378499212197483504925285975681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_efcbc7787d0f54aa
  have hBridge2 : q11EdgeS003G024082P06AtanP1 = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4bbe4b1474b3efa2
  have hBridge3 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge10 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1966110723865574209 : Int) * (1966110723865574209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3865591378499212197483504925285975681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P06AtanP1 * (q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (3865591378499212197483504925285975681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3865591378499212197483504925285975681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3865591378499212197483504925285975681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P06AtanP1 * (q11EdgeS003G024082P06AtanDown ^ 2)) = q11EdgeS003G024082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06AtanDown ^ 2) 1 q11EdgeS003G024082P06AtanP1 q11EdgeS003G024082P06AtanP2 q11EdgeS003G024082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2a7450ba17888110 : q11EdgeS003G024082P06AtanP3 = N3.frac (7600180663349608948286387854188007194183339861874811329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanP3_exact : (q11EdgeS003G024082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G024082P06AtanP3 = N3.frac (7600180663349608948286387854188007194183339861874811329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a7450ba17888110
  have hBridge2 : q11EdgeS003G024082P06AtanP2 = N3.frac (3865591378499212197483504925285975681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_efcbc7787d0f54aa
  have hBridge3 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge10 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3865591378499212197483504925285975681 : Int) * (1966110723865574209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7600180663349608948286387854188007194183339861874811329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P06AtanP2 * (q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (7600180663349608948286387854188007194183339861874811329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7600180663349608948286387854188007194183339861874811329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7600180663349608948286387854188007194183339861874811329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P06AtanP2 * (q11EdgeS003G024082P06AtanDown ^ 2)) = q11EdgeS003G024082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06AtanDown ^ 2) 2 q11EdgeS003G024082P06AtanP2 q11EdgeS003G024082P06AtanP3 q11EdgeS003G024082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e27ff4ea33194c28 : q11EdgeS003G024082P06AtanP4 = N3.frac (14942796705527439617018552690928313474840999394776959239469239940123413761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanP4_exact : (q11EdgeS003G024082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G024082P06AtanP4 = N3.frac (14942796705527439617018552690928313474840999394776959239469239940123413761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e27ff4ea33194c28
  have hBridge2 : q11EdgeS003G024082P06AtanP3 = N3.frac (7600180663349608948286387854188007194183339861874811329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a7450ba17888110
  have hBridge3 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge10 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7600180663349608948286387854188007194183339861874811329 : Int) * (1966110723865574209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14942796705527439617018552690928313474840999394776959239469239940123413761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P06AtanP3 * (q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (14942796705527439617018552690928313474840999394776959239469239940123413761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14942796705527439617018552690928313474840999394776959239469239940123413761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14942796705527439617018552690928313474840999394776959239469239940123413761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P06AtanP3 * (q11EdgeS003G024082P06AtanDown ^ 2)) = q11EdgeS003G024082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06AtanDown ^ 2) 3 q11EdgeS003G024082P06AtanP3 q11EdgeS003G024082P06AtanP4 q11EdgeS003G024082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d5d22ece5dad36f0 : q11EdgeS003G024082P06AtanP5 = N3.frac (29379192847280671840389909209870758630965376041797029205957942700065350679871390431557290049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanP5_exact : (q11EdgeS003G024082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G024082P06AtanP5 = N3.frac (29379192847280671840389909209870758630965376041797029205957942700065350679871390431557290049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d5d22ece5dad36f0
  have hBridge2 : q11EdgeS003G024082P06AtanP4 = N3.frac (14942796705527439617018552690928313474840999394776959239469239940123413761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e27ff4ea33194c28
  have hBridge3 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge10 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14942796705527439617018552690928313474840999394776959239469239940123413761 : Int) * (1966110723865574209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (29379192847280671840389909209870758630965376041797029205957942700065350679871390431557290049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P06AtanP4 * (q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (29379192847280671840389909209870758630965376041797029205957942700065350679871390431557290049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29379192847280671840389909209870758630965376041797029205957942700065350679871390431557290049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (29379192847280671840389909209870758630965376041797029205957942700065350679871390431557290049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P06AtanP4 * (q11EdgeS003G024082P06AtanDown ^ 2)) = q11EdgeS003G024082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06AtanDown ^ 2) 4 q11EdgeS003G024082P06AtanP4 q11EdgeS003G024082P06AtanP5 q11EdgeS003G024082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6b02e7f3dc512f20 : q11EdgeS003G024082P06AtanP6 = N3.frac (57762746115553301905878170327757425904401522571732213585144101123115003112326871151441676548685465399346746241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanP6_exact : (q11EdgeS003G024082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G024082P06AtanP6 = N3.frac (57762746115553301905878170327757425904401522571732213585144101123115003112326871151441676548685465399346746241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6b02e7f3dc512f20
  have hBridge2 : q11EdgeS003G024082P06AtanP5 = N3.frac (29379192847280671840389909209870758630965376041797029205957942700065350679871390431557290049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d5d22ece5dad36f0
  have hBridge3 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1402180703 : Int) * (1402180703 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1966110723865574209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P06AtanDown ^ 2) = (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanDown) := pow_two q11EdgeS003G024082P06AtanDown
  have hBridge10 : (q11EdgeS003G024082P06AtanDown ^ 2) = N3.frac (1966110723865574209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29379192847280671840389909209870758630965376041797029205957942700065350679871390431557290049 : Int) * (1966110723865574209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (57762746115553301905878170327757425904401522571732213585144101123115003112326871151441676548685465399346746241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P06AtanP5 * (q11EdgeS003G024082P06AtanDown ^ 2)) = N3.frac (57762746115553301905878170327757425904401522571732213585144101123115003112326871151441676548685465399346746241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57762746115553301905878170327757425904401522571732213585144101123115003112326871151441676548685465399346746241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (57762746115553301905878170327757425904401522571732213585144101123115003112326871151441676548685465399346746241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P06AtanP5 * (q11EdgeS003G024082P06AtanDown ^ 2)) = q11EdgeS003G024082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P06AtanDown ^ 2) 5 q11EdgeS003G024082P06AtanP5 q11EdgeS003G024082P06AtanP6 q11EdgeS003G024082P06AtanP5_exact hBridge19
def q11EdgeS003G024082P06AtanSeries : QI := ⟨((2560693124294100859044742373724290138915570192744328856035899393030802740051586991784000242511371719971315073079830298807264992017372400150373869628809578701 : Rat) / (585 * 2 ^ 520)), ((2560693126120323760979597829082524525634015197603793098526901859510987869561801853244729015812466336483581491458400267635989720199305429881195191180108199731 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS003G024082P06AtanShifted : QI := ⟨((47155991744827891641921539459813453932148553002452605578011425582987250735116690483199292465251179633345566080261113736471476906947187482105242841964469420469775437323013437 : Rat) / (55789947509765625 * 2 ^ 520)), ((47155991745002053830065342301623169305186163721401168130901594928562966638780895651454552125551312709727627448074750600512847591603898043064347159108017704777289228078314179 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS003G024082P06AtanPositive : QI := ⟨((253641059923316088117635548969356031434157119576416059893615058664587905493487956979826044597823847699190253409040224651568051310470544754430507022432436115267969469741763901 : Rat) / (55789947509765625 * 2 ^ 520)), ((253641059923490250306736818563975368304173588281686695198528595808631217848076024873249423393572348082875671278859188481576056350234566636159807387115655877043581854816957123 : Rat) / (55789947509765625 * 2 ^ 520))⟩
def q11EdgeS003G024082P06AtanValue : QI := ⟨((1456349757569 : Rat) / 1099511627776), ((1456349757571 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_581356410168271a : q11EdgeS003G024082P06AtanSeries.lo = N3.frac (2560693124294100859044742373724290138915570192744328856035899393030802740051586991784000242511371719971315073079830298807264992017372400150373869628809578701) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1aef9a10653c759 : q11EdgeS003G024082P06AtanSeries.hi = N3.frac (2560693126120323760979597829082524525634015197603793098526901859510987869561801853244729015812466336483581491458400267635989720199305429881195191180108199731) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanSeries_exact : atser q11EdgeS003G024082P06AtanRatio = q11EdgeS003G024082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082P06AtanRatio q11EdgeS003G024082P06AtanDown q11EdgeS003G024082P06AtanUp q11EdgeS003G024082P06AtanH0 q11EdgeS003G024082P06AtanP6 q11EdgeS003G024082P06AtanSeries
    q11EdgeS003G024082P06AtanDown_exact q11EdgeS003G024082P06AtanUp_exact q11EdgeS003G024082P06AtanH0_exact q11EdgeS003G024082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P06AtanDown = N3.frac (1402180703) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082P06AtanUp = N3.frac (43818147) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G024082P06AtanH0 = N3.frac (116201181520167095212994837530590050173209901959061210702405843649788821423265890211919119682526551047301841230098643473049) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_45220138c2845640
  have hBridge7 : q11EdgeS003G024082P06AtanP6 = N3.frac (57762746115553301905878170327757425904401522571732213585144101123115003112326871151441676548685465399346746241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6b02e7f3dc512f20
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1402180703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1402180703 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G024082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (1402180703 : Int) * (116201181520167095212994837530590050173209901959061210702405843649788821423265890211919119682526551047301841230098643473049 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (162935054393378506243225036024013540556676732095517525642730549640168975424816426493269570215586216163671081989214100664386208373447 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanH0) = N3.frac (162935054393378506243225036024013540556676732095517525642730549640168975424816426493269570215586216163671081989214100664386208373447) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1402180703 : Int) * (57762746115553301905878170327757425904401522571732213585144101123115003112326871151441676548685465399346746241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (80993807955517048100355492702528647868104137713901843172563506069112484613889680156918909486534399599538196384967987423 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanP6) = N3.frac (80993807955517048100355492702528647868104137713901843172563506069112484613889680156918909486534399599538196384967987423) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (80993807955517048100355492702528647868104137713901843172563506069112484613889680156918909486534399599538196384967987423 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (80993807955517048100355492702528647868104137713901843172563506069112484613889680156918909486534399599538196384967987423 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanP6) / (13 : Rat)) = N3.frac (80993807955517048100355492702528647868104137713901843172563506069112484613889680156918909486534399599538196384967987423) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((162935054393378506243225036024013540556676732095517525642730549640168975424816426493269570215586216163671081989214100664386208373447 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (80993807955517048100355492702528647868104137713901843172563506069112484613889680156918909486534399599538196384967987423 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (2560693124294100859044742373724290138915570192744328856035899393030802740051586991784000242511371719971315073079830298807264992017372400150373869628809578701 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanH0) - ((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanP6) / (13 : Rat))) = N3.frac (2560693124294100859044742373724290138915570192744328856035899393030802740051586991784000242511371719971315073079830298807264992017372400150373869628809578701) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((162935054393378506243225036024013540556676732095517525642730549640168975424816426493269570215586216163671081989214100664386208373447 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (80993807955517048100355492702528647868104137713901843172563506069112484613889680156918909486534399599538196384967987423 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (2560693124294100859044742373724290146205012908740863185067893736258381048180959386035166128042087266191438688329901512929966845805468364108811544275928446771 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanH0) + ((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanP6) / (13 : Rat))) = N3.frac (2560693124294100859044742373724290146205012908740863185067893736258381048180959386035166128042087266191438688329901512929966845805468364108811544275928446771) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((43818147 : Int) * 1099511627776 - (1402180703 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G024082P06AtanUp - q11EdgeS003G024082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((2560693124294100859044742373724290146205012908740863185067893736258381048180959386035166128042087266191438688329901512929966845805468364108811544275928446771 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (2560693126120323760979597829082524525634015197603793098526901859510987869561801853244729015812466336483581491458400267635989720199305429881195191180108199731 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanH0) + ((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P06AtanUp - q11EdgeS003G024082P06AtanDown)) = N3.frac (2560693126120323760979597829082524525634015197603793098526901859510987869561801853244729015812466336483581491458400267635989720199305429881195191180108199731) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G024082P06AtanSeries.lo = N3.frac (2560693124294100859044742373724290138915570192744328856035899393030802740051586991784000242511371719971315073079830298807264992017372400150373869628809578701) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_581356410168271a
  have hBridge52 : q11EdgeS003G024082P06AtanSeries.hi = N3.frac (2560693126120323760979597829082524525634015197603793098526901859510987869561801853244729015812466336483581491458400267635989720199305429881195191180108199731) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1aef9a10653c759
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (2560693124294100859044742373724290138915570192744328856035899393030802740051586991784000242511371719971315073079830298807264992017372400150373869628809578701 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (2560693124294100859044742373724290138915570192744328856035899393030802740051586991784000242511371719971315073079830298807264992017372400150373869628809578701 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanH0) - ((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanP6) / (13 : Rat))) = q11EdgeS003G024082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (2560693126120323760979597829082524525634015197603793098526901859510987869561801853244729015812466336483581491458400267635989720199305429881195191180108199731 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (2560693126120323760979597829082524525634015197603793098526901859510987869561801853244729015812466336483581491458400267635989720199305429881195191180108199731 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanH0) + ((q11EdgeS003G024082P06AtanDown * q11EdgeS003G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P06AtanUp - q11EdgeS003G024082P06AtanDown)) = q11EdgeS003G024082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a7a93c2b0cf9312f : q11EdgeS003G024082P06AtanShifted.lo = N3.frac (47155991744827891641921539459813453932148553002452605578011425582987250735116690483199292465251179633345566080261113736471476906947187482105242841964469420469775437323013437) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68ef32c18a2c0e72 : q11EdgeS003G024082P06AtanShifted.hi = N3.frac (47155991745002053830065342301623169305186163721401168130901594928562966638780895651454552125551312709727627448074750600512847591603898043064347159108017704777289228078314179) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanShifted_exact : atanS q11EdgeS003G024082P06AtanReduced = q11EdgeS003G024082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082P06AtanReduced q11EdgeS003G024082P06AtanRatio q11EdgeS003G024082P06AtanIndex q11EdgeS003G024082P06AtanSeries q11EdgeS003G024082P06AtanShifted
    q11EdgeS003G024082P06AtanIndex_exact q11EdgeS003G024082P06AtanRatio_exact q11EdgeS003G024082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082P06AtanSeries.lo = N3.frac (2560693124294100859044742373724290138915570192744328856035899393030802740051586991784000242511371719971315073079830298807264992017372400150373869628809578701) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_581356410168271a
  have hBridge9 : q11EdgeS003G024082P06AtanSeries.hi = N3.frac (2560693126120323760979597829082524525634015197603793098526901859510987869561801853244729015812466336483581491458400267635989720199305429881195191180108199731) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1aef9a10653c759
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((244978663126864154172 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (2560693124294100859044742373724290138915570192744328856035899393030802740051586991784000242511371719971315073079830298807264992017372400150373869628809578701 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (47155991744827891641921539459813453932148553002452605578011425582987250735116690483199292465251179633345566080261113736471476906947187482105242841964469420469775437323013437 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G024082P06AtanSeries.lo) = N3.frac (47155991744827891641921539459813453932148553002452605578011425582987250735116690483199292465251179633345566080261113736471476906947187482105242841964469420469775437323013437) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt18 : ((244978663126864154174 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (2560693126120323760979597829082524525634015197603793098526901859510987869561801853244729015812466336483581491458400267635989720199305429881195191180108199731 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (47155991745002053830065342301623169305186163721401168130901594928562966638780895651454552125551312709727627448074750600512847591603898043064347159108017704777289228078314179 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G024082P06AtanSeries.hi) = N3.frac (47155991745002053830065342301623169305186163721401168130901594928562966638780895651454552125551312709727627448074750600512847591603898043064347159108017704777289228078314179) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082P06AtanShifted.lo = N3.frac (47155991744827891641921539459813453932148553002452605578011425582987250735116690483199292465251179633345566080261113736471476906947187482105242841964469420469775437323013437) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7a93c2b0cf9312f
  have hBridge21 : q11EdgeS003G024082P06AtanShifted.hi = N3.frac (47155991745002053830065342301623169305186163721401168130901594928562966638780895651454552125551312709727627448074750600512847591603898043064347159108017704777289228078314179) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68ef32c18a2c0e72
  have hInt22 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (47155991744827891641921539459813453932148553002452605578011425582987250735116690483199292465251179633345566080261113736471476906947187482105242841964469420469775437323013437 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (47155991744827891641921539459813453932148553002452605578011425582987250735116690483199292465251179633345566080261113736471476906947187482105242841964469420469775437323013437 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G024082P06AtanSeries.lo) = q11EdgeS003G024082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt27 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt28 : (47155991745002053830065342301623169305186163721401168130901594928562966638780895651454552125551312709727627448074750600512847591603898043064347159108017704777289228078314179 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (47155991745002053830065342301623169305186163721401168130901594928562966638780895651454552125551312709727627448074750600512847591603898043064347159108017704777289228078314179 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G024082P06AtanSeries.hi) = q11EdgeS003G024082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c43b4f111939e3d0 : q11EdgeS003G024082P06AtanPositive.lo = N3.frac (253641059923316088117635548969356031434157119576416059893615058664587905493487956979826044597823847699190253409040224651568051310470544754430507022432436115267969469741763901) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dea1d5ddd26205cf : q11EdgeS003G024082P06AtanPositive.hi = N3.frac (253641059923490250306736818563975368304173588281686695198528595808631217848076024873249423393572348082875671278859188481576056350234566636159807387115655877043581854816957123) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P06AtanPositive_exact : atanP q11EdgeS003G024082P06AtanMagnitude = q11EdgeS003G024082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082P06AtanMagnitude q11EdgeS003G024082P06AtanReduced q11EdgeS003G024082P06AtanShifted q11EdgeS003G024082P06AtanPositive
    q11EdgeS003G024082P06AtanReduced_exact q11EdgeS003G024082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P06AtanMagnitude = N3.frac (6900048841408396878801) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (6900048841408396878801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5165684216558396878800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082P06AtanShifted.lo = N3.frac (47155991744827891641921539459813453932148553002452605578011425582987250735116690483199292465251179633345566080261113736471476906947187482105242841964469420469775437323013437) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7a93c2b0cf9312f
  have hBridge24 : q11EdgeS003G024082P06AtanShifted.hi = N3.frac (47155991745002053830065342301623169305186163721401168130901594928562966638780895651454552125551312709727627448074750600512847591603898043064347159108017704777289228078314179) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68ef32c18a2c0e72
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt32 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt33 : ((157079632679489661923 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (47155991745002053830065342301623169305186163721401168130901594928562966638780895651454552125551312709727627448074750600512847591603898043064347159108017704777289228078314179 : Int) * 100000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (253641059923316088117635548969356031434157119576416059893615058664587905493487956979826044597823847699190253409040224651568051310470544754430507022432436115267969469741763901 : Int) * 100000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P06AtanShifted.hi) = N3.frac (253641059923316088117635548969356031434157119576416059893615058664587905493487956979826044597823847699190253409040224651568051310470544754430507022432436115267969469741763901) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt42 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt43 : ((314159265358979323847 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) - (47155991744827891641921539459813453932148553002452605578011425582987250735116690483199292465251179633345566080261113736471476906947187482105242841964469420469775437323013437 : Int) * 200000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (253641059923490250306736818563975368304173588281686695198528595808631217848076024873249423393572348082875671278859188481576056350234566636159807387115655877043581854816957123 : Int) * 200000000000000000000 * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P06AtanShifted.lo) = N3.frac (253641059923490250306736818563975368304173588281686695198528595808631217848076024873249423393572348082875671278859188481576056350234566636159807387115655877043581854816957123) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082P06AtanPositive.lo = N3.frac (253641059923316088117635548969356031434157119576416059893615058664587905493487956979826044597823847699190253409040224651568051310470544754430507022432436115267969469741763901) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c43b4f111939e3d0
  have hBridge46 : q11EdgeS003G024082P06AtanPositive.hi = N3.frac (253641059923490250306736818563975368304173588281686695198528595808631217848076024873249423393572348082875671278859188481576056350234566636159807387115655877043581854816957123) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dea1d5ddd26205cf
  have hInt47 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt48 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt49 : (253641059923316088117635548969356031434157119576416059893615058664587905493487956979826044597823847699190253409040224651568051310470544754430507022432436115267969469741763901 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (253641059923316088117635548969356031434157119576416059893615058664587905493487956979826044597823847699190253409040224651568051310470544754430507022432436115267969469741763901 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P06AtanShifted.hi) = q11EdgeS003G024082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt52 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt53 : (253641059923490250306736818563975368304173588281686695198528595808631217848076024873249423393572348082875671278859188481576056350234566636159807387115655877043581854816957123 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (253641059923490250306736818563975368304173588281686695198528595808631217848076024873249423393572348082875671278859188481576056350234566636159807387115655877043581854816957123 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P06AtanShifted.lo) = q11EdgeS003G024082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082P06AtanValue_exact : atanI q11EdgeS003G024082P06AtanArgument = q11EdgeS003G024082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082P06AtanArgument q11EdgeS003G024082P06AtanMagnitude q11EdgeS003G024082P06AtanPositive q11EdgeS003G024082P06AtanValue
    q11EdgeS003G024082P06AtanMagnitude_exact q11EdgeS003G024082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P06AtanArgument = N3.frac (6900048841408396878801) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (6900048841408396878801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6900048841408396878801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P06AtanPositive.lo = N3.frac (253641059923316088117635548969356031434157119576416059893615058664587905493487956979826044597823847699190253409040224651568051310470544754430507022432436115267969469741763901) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c43b4f111939e3d0
  have hBridge10 : q11EdgeS003G024082P06AtanPositive.hi = N3.frac (253641059923490250306736818563975368304173588281686695198528595808631217848076024873249423393572348082875671278859188481576056350234566636159807387115655877043581854816957123) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dea1d5ddd26205cf
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (1456349757569 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) ≤ (253641059923316088117635548969356031434157119576416059893615058664587905493487956979826044597823847699190253409040224651568051310470544754430507022432436115267969469741763901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 181246434827975359893975192091048807763629432838545366321585241799475725119482121985312204630936562207850763889468888211247591331458210274668043650178854110038405157985714176 rfl
  have hInt13 : (253641059923316088117635548969356031434157119576416059893615058664587905493487956979826044597823847699190253409040224651568051310470544754430507022432436115267969469741763901 : Int) * 1099511627776 < ((1456349757569 : Int)+1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10246915733948939501796405173365742641044126854973923863187303234148101970191339475359095770128830985476107131993375942791618176476085218951675213799641889961594842014285823 rfl
  have hBridge14 : (rdn q11EdgeS003G024082P06AtanPositive.lo) = N3.frac (1456349757569) 1099511627776 := root129_rdn_cert (1456349757569 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt16 : ((1456349757571 : Int)-1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) < (253641059923490250306736818563975368304173588281686695198528595808631217848076024873249423393572348082875671278859188481576056350234566636159807387115655877043581854816957123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 181246436301819518986326327864134691418435287864163392321713246005789729474551165371917189406785524973931276033775600438559687924189512547525707648834875683289832836927848447 rfl
  have hInt17 : (253641059923490250306736818563975368304173588281686695198528595808631217848076024873249423393572348082875671278859188481576056350234566636159807387115655877043581854816957123 : Int) * 1099511627776 ≤ (1456349757571 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10246914260104780409445269400279858986238271829355897863059299027834097615122296088754110994279868219395594987686663715479521583744782946094011215143620316710167163072151552 rfl
  have hBridge18 : (rup q11EdgeS003G024082P06AtanPositive.hi) = N3.frac (1456349757571) 1099511627776 := root129_rup_cert (1456349757571 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082P06AtanValue.lo = N3.frac (1456349757569) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G024082P06AtanValue.hi = N3.frac (1456349757571) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1456349757569 : Int) * 1099511627776 = (1456349757569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082P06AtanPositive.lo) = q11EdgeS003G024082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1456349757571 : Int) * 1099511627776 = (1456349757571 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082P06AtanPositive.hi) = q11EdgeS003G024082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082P06 : EV := ⟨⟨((-31244989175 : Rat) / 68719476736), ((-499919826797 : Rat) / 1099511627776)⟩, ⟨((725760776529 : Rat) / 2199023255552), ((725760776531 : Rat) / 2199023255552)⟩, ⟨((1456349757569 : Rat) / 1099511627776), ((1456349757571 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082P06AtU_exact : edge q11EdgeS003G024082P06U q11EdgeS003G024082Y = q11EdgeS003G024082P06 := by
  refine q11Edge082_exact q11EdgeS003G024082P06U q11EdgeS003G024082Y q11EdgeS003G024082P06LogArgument q11EdgeS003G024082P06AtanArgument q11EdgeS003G024082P06LogValue q11EdgeS003G024082P06AtanValue q11EdgeS003G024082P06
    q11EdgeS003G024082P06LogArgument_exact q11EdgeS003G024082P06AtanArgument_exact q11EdgeS003G024082P06LogValue_exact q11EdgeS003G024082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P06U = N3.frac (6900048841408396878801) (5114720186568947245000) := rfl
  have hBridge5 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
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
  have hInt17 : 0 < (5114720186568947245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5114720186568947244999 rfl
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (6900048841408396878801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6900048841408396878801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082P06LogValue.lo = N3.frac (725760776529) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G024082P06LogValue.hi = N3.frac (725760776531) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (725760776529 : Int) * (2199023255552 : Int) = (725760776529 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.lo) = N3.frac (725760776529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (725760776531 : Int) * (2199023255552 : Int) = (725760776531 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.hi) = N3.frac (725760776531) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082P06AtanValue.lo = N3.frac (1456349757569) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G024082P06AtanValue.hi = N3.frac (1456349757571) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((725760776529 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1473262479023 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1473262479023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6900048841408396878801 : Int) * (-1473262479023 : Int) * (11247388635906379195609241354240000 : Int) = (-10165583061473113760430616935891423 : Int) * 5114720186568947245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10165583061473113760430616935891423) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (1456349757569 : Int) * (8787022371801858746569719808 : Int) = (3946627345213354895296328125 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082P06AtanValue.lo) = N3.frac (3946627345213354895296328125) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10165583061473113760430616935891423 : Int) * 8787022371801858746569719808 + (3946627345213354895296328125 : Int) * 11247388635906379195609241354240000) * (11247388635906379195609241354240000 : Int) = (-5113900059600019494451316935891423 : Int) * 11247388635906379195609241354240000 * 8787022371801858746569719808 := rfl
  have hBridge57 : ((q11EdgeS003G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P06AtanValue.lo)) = N3.frac (-5113900059600019494451316935891423) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((725760776531 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1473262479021 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1473262479021) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6900048841408396878801 : Int) * (-1473262479021 : Int) * (11247388635906379195609241354240000 : Int) = (-10165583061459313662747800142133821 : Int) * 5114720186568947245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10165583061459313662747800142133821) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1456349757571 : Int) * (8787022371801858746569719808 : Int) = (3946627345218774784748984375 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082P06AtanValue.hi) = N3.frac (3946627345218774784748984375) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10165583061459313662747800142133821 : Int) * 8787022371801858746569719808 + (3946627345218774784748984375 : Int) * 11247388635906379195609241354240000) * (11247388635906379195609241354240000 : Int) = (-5113900059579281938269100142133821 : Int) * 11247388635906379195609241354240000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P06AtanValue.hi)) = N3.frac (-5113900059579281938269100142133821) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11247388635906379195609241354240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-499919826800 : Int) * 11247388635906379195609241354240000 ≤ (-5113900059600019494451316935891423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4498658595174122203105305034752 rfl
  have hInt80 : (-5113900059600019494451316935891423 : Int) * 1099511627776 < ((-499919826800 : Int)+1) * 11247388635906379195609241354240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11242889977311205073406136049205247 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P06AtanValue.lo))) = N3.frac (-499919826800) 1099511627776 := root129_rdn_cert (-499919826800 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11247388635906379195609241354240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-499919826797 : Int)-1) * 11247388635906379195609241354240000 < (-5113900059579281938269100142133821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310905540787854699529273190907903 rfl
  have hInt84 : (-5113900059579281938269100142133821 : Int) * 1099511627776 ≤ (-499919826797 : Int) * 11247388635906379195609241354240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10936483095118524496079968163332096 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P06AtanValue.hi))) = N3.frac (-499919826797) 1099511627776 := root129_rup_cert (-499919826797 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082P06.g.lo = N3.frac (-31244989175) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-499919826800 : Int) * 68719476736 = (-31244989175 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P06AtanValue.lo))) = q11EdgeS003G024082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082P06.g.hi = N3.frac (-499919826797) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-499919826797 : Int) * 1099511627776 = (-499919826797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P06AtanValue.hi))) = q11EdgeS003G024082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082P06.l.lo = N3.frac (725760776529) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (725760776529 : Int) * 2199023255552 = (725760776529 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.lo) = q11EdgeS003G024082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082P06.l.hi = N3.frac (725760776531) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (725760776531 : Int) * 2199023255552 = (725760776531 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P06LogValue.hi) = q11EdgeS003G024082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082P06.a.lo = N3.frac (1456349757569) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1456349757569 : Int) * 1099511627776 = (1456349757569 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G024082P06AtanValue.lo = q11EdgeS003G024082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082P06.a.hi = N3.frac (1456349757571) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1456349757571 : Int) * 1099511627776 = (1456349757571 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082P06AtanValue.hi = q11EdgeS003G024082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082P06_exact : edge (q11EdgeS003G024082X - pinnedEdge 6) q11EdgeS003G024082Y = q11EdgeS003G024082P06 := by
  rw [q11EdgeS003G024082P06U_exact]
  exact q11EdgeS003G024082P06AtU_exact

end Li2Lean.P0.Q11Data
end
