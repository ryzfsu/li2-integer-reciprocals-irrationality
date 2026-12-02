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
def q11EdgeS003G024082P04U : Rat := ((8178728888050633690051 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082P04LogArgument : Rat := ((69899626876165036228577367557144180736382601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082P04AtanArgument : Rat := ((8178728888050633690051 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082P04U_exact : q11EdgeS003G024082X - pinnedEdge 4 = q11EdgeS003G024082P04U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 32 - (24 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (8178728888050633690051 : Int) * 5114720186568947245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G024082X - pinnedEdge 4) = N3.frac (8178728888050633690051) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082P04U = N3.frac (8178728888050633690051) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8178728888050633690051 : Int) * 5114720186568947245000 = (8178728888050633690051 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X - pinnedEdge 4) = q11EdgeS003G024082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082P04LogArgument_exact : q11EdgeS003G024082P04U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082P04LogArgument := by
  have hBridge1 : q11EdgeS003G024082P04U = N3.frac (8178728888050633690051) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8178728888050633690051 : Int) * (8178728888050633690051 : Int) * (26160362586895886513864876107593090025000000 : Int) = (66891606224233954991054867557144180736382601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082P04U * q11EdgeS003G024082P04U) = N3.frac (66891606224233954991054867557144180736382601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04U ^ 2) = (q11EdgeS003G024082P04U * q11EdgeS003G024082P04U) := pow_two q11EdgeS003G024082P04U
  have hBridge8 : (q11EdgeS003G024082P04U ^ 2) = N3.frac (66891606224233954991054867557144180736382601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((66891606224233954991054867557144180736382601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (69899626876165036228577367557144180736382601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082P04U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (69899626876165036228577367557144180736382601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082P04LogArgument = N3.frac (69899626876165036228577367557144180736382601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69899626876165036228577367557144180736382601 : Int) * 26160362586895886513864876107593090025000000 = (69899626876165036228577367557144180736382601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082P04U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082P04AtanArgument_exact : q11EdgeS003G024082P04U / q11EdgeS003G024082Y = q11EdgeS003G024082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G024082P04U = N3.frac (8178728888050633690051) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8178728888050633690051 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (8178728888050633690051 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082P04U / q11EdgeS003G024082Y) = N3.frac (8178728888050633690051) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082P04AtanArgument = N3.frac (8178728888050633690051) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8178728888050633690051 : Int) * 1734364624850000000000 = (8178728888050633690051 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082P04U / q11EdgeS003G024082Y) = q11EdgeS003G024082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082P04LogK : Int := 2
def q11EdgeS003G024082P04LogDown : Rat := ((183616177605 : Rat) / 274877906944)
def q11EdgeS003G024082P04LogUp : Rat := ((734464710421 : Rat) / 1099511627776)
def q11EdgeS003G024082P04LogY : Rat := ((-91261729339 : Rat) / 458494084549)
theorem q11EdgeS003G024082P04LogK_exact : logRed q11EdgeS003G024082P04LogArgument = q11EdgeS003G024082P04LogK := by
  have hBridge1 : q11EdgeS003G024082P04LogArgument = N3.frac (69899626876165036228577367557144180736382601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (790878267434360392218329308451599345377401 : Int) * 69899626876165036228577367557144180736382601 + (-2113200671989969979583882911672245215349515 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082P04LogArgument.num = (69899626876165036228577367557144180736382601 : Int) ∧ q11EdgeS003G024082P04LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (790878267434360392218329308451599345377401) (-2113200671989969979583882911672245215349515) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69899626876165036228577367557144180736382601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69899626876165036228577367557144180736382601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69899626876165036228577367557144180736382601 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (69899626876165036228577367557144180736382601 : Int) * 1 * (52320725173791773027729752215186180050000000 : Int) = (69899626876165036228577367557144180736382601 : Int) * 26160362586895886513864876107593090025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082P04LogArgument / pow2z (1 : Int)) = N3.frac (69899626876165036228577367557144180736382601) (52320725173791773027729752215186180050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (52320725173791773027729752215186180050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52320725173791773027729752215186180049999999 rfl
  have hInt41 : (4 : Int) * 52320725173791773027729752215186180050000000 < (69899626876165036228577367557144180736382601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415979933328016574813093810687822009147802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G024082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G024082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69899626876165036228577367557144180736382601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G024082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G024082P04LogDown_exact : rdn (q11EdgeS003G024082P04LogArgument / pow2z q11EdgeS003G024082P04LogK) = q11EdgeS003G024082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P04LogArgument = N3.frac (69899626876165036228577367557144180736382601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104641450347583546055459504430372360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69899626876165036228577367557144180736382601 : Int) * 1 * (104641450347583546055459504430372360100000000 : Int) = (69899626876165036228577367557144180736382601 : Int) * 26160362586895886513864876107593090025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P04LogArgument / pow2z q11EdgeS003G024082P04LogK) = N3.frac (69899626876165036228577367557144180736382601) (104641450347583546055459504430372360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104641450347583546055459504430372360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734464710420 : Int) * 104641450347583546055459504430372360100000000 ≤ (69899626876165036228577367557144180736382601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80499459721315230018508345767513729434725376 rfl
  have hInt18 : (69899626876165036228577367557144180736382601 : Int) * 1099511627776 < ((734464710420 : Int)+1) * 104641450347583546055459504430372360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24141990626268316036951158662858630665274623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082P04LogArgument / pow2z q11EdgeS003G024082P04LogK)) = N3.frac (734464710420) 1099511627776 := root129_rdn_cert (734464710420 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P04LogDown = N3.frac (183616177605) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734464710420 : Int) * 274877906944 = (183616177605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082P04LogArgument / pow2z q11EdgeS003G024082P04LogK)) = q11EdgeS003G024082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P04LogUp_exact : rup (q11EdgeS003G024082P04LogArgument / pow2z q11EdgeS003G024082P04LogK) = q11EdgeS003G024082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G024082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P04LogArgument = N3.frac (69899626876165036228577367557144180736382601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (104641450347583546055459504430372360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69899626876165036228577367557144180736382601 : Int) * 1 * (104641450347583546055459504430372360100000000 : Int) = (69899626876165036228577367557144180736382601 : Int) * 26160362586895886513864876107593090025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P04LogArgument / pow2z q11EdgeS003G024082P04LogK) = N3.frac (69899626876165036228577367557144180736382601) (104641450347583546055459504430372360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (104641450347583546055459504430372360100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734464710421 : Int)-1) * 104641450347583546055459504430372360100000000 < (69899626876165036228577367557144180736382601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80499459721315230018508345767513729434725375 rfl
  have hInt18 : (69899626876165036228577367557144180736382601 : Int) * 1099511627776 ≤ (734464710421 : Int) * 104641450347583546055459504430372360100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24141990626268316036951158662858630665274624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082P04LogArgument / pow2z q11EdgeS003G024082P04LogK)) = N3.frac (734464710421) 1099511627776 := root129_rup_cert (734464710421 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082P04LogUp = N3.frac (734464710421) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734464710421 : Int) * 1099511627776 = (734464710421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082P04LogArgument / pow2z q11EdgeS003G024082P04LogK)) = q11EdgeS003G024082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082P04LogY_exact : logCoordinate q11EdgeS003G024082P04LogDown = q11EdgeS003G024082P04LogY := by
  have hBridge1 : q11EdgeS003G024082P04LogDown = N3.frac (183616177605) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183616177605 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91261729339 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082P04LogDown - (1 : Rat)) = N3.frac (-91261729339) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183616177605 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458494084549 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082P04LogDown + (1 : Rat)) = N3.frac (458494084549) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91261729339 : Int) * 274877906944 * (458494084549 : Int) = (-91261729339 : Int) * 274877906944 * (458494084549 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082P04LogDown - (1 : Rat)) / (q11EdgeS003G024082P04LogDown + (1 : Rat))) = N3.frac (-91261729339) (458494084549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082P04LogDown = ((q11EdgeS003G024082P04LogDown - (1 : Rat)) / (q11EdgeS003G024082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082P04LogDown = N3.frac (-91261729339) (458494084549) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt23 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91261729339 : Int) * 458494084549 = (-91261729339 : Int) * 458494084549 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082P04LogDown = q11EdgeS003G024082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082P04LogH0 : Rat := ((131064288649704842735544594499356683159993994874012466566119314405066225806972501935290767807161613801616645529198960548 : Rat) / 129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315)
def q11EdgeS003G024082P04LogH1 : Rat := ((210066449456640092110204104210890545342693197009423775234178704192899363459679122828545671540073 : Rat) / 615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315)
def q11EdgeS003G024082P04LogH2 : Rat := ((602341466692649067374481018465546835637429715594721076311082891996664608 : Rat) / 2926260430073610173956988890117126169372649695057199929070582488668263315)
def q11EdgeS003G024082P04LogH3 : Rat := ((410373144089508285399146507151570172155001158109 : Rat) / 2784040166327174444919073633061333794249107488463)
def q11EdgeS003G024082P04LogH4 : Rat := ((217031219128016836932700 : Rat) / 1891951430097830044800609)
def q11EdgeS003G024082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P04LogP1 : Rat := ((8328703241944893376921 : Rat) / 210216825566425560533401)
def q11EdgeS003G024082P04LogP2 : Rat := ((69367297692383377143415558095671170975440241 : Rat) / 44191113751224991189191644969227520543636626801)
def q11EdgeS003G024082P04LogP3 : Rat := ((577739637175509954393330900411248522982442859353491171873124077961 : Rat) / 9289715651027333885577742508308337045627459349387936282763753932280201)
def q11EdgeS003G024082P04LogP4 : Rat := ((4811821989143736199735378170207578940591296993329382999613019873150875194587603762138081 : Rat) / 1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601)
def q11EdgeS003G024082P04LogP5 : Rat := ((40076237400643161230049815807591265191106506905458981825937495076666817899288494635283722214992656399180628601 : Rat) / 410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001)
def q11EdgeS003G024082P04LogP6 : Rat := ((333783088363689883712982843340104837399948205793012570252721256135416916064624418220544723145688864703722008253804020177246405917521 : Rat) / 86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401)
theorem q11EdgeS003G024082P04LogH6_exact : hsum (q11EdgeS003G024082P04LogY ^ 2) 6 0 = q11EdgeS003G024082P04LogH6 := by
  have hBridge1 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt2 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge6 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge8 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082P04LogH5_exact : hsum (q11EdgeS003G024082P04LogY ^ 2) 5 1 = q11EdgeS003G024082P04LogH5 := by
  have hBridge1 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt2 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge6 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge8 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8328703241944893376921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210216825566425560533401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH6)) = q11EdgeS003G024082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 5 0 q11EdgeS003G024082P04LogH6 q11EdgeS003G024082P04LogH5 q11EdgeS003G024082P04LogH6_exact hBridge32
theorem q11EdgeS003G024082P04LogH4_exact : hsum (q11EdgeS003G024082P04LogY ^ 2) 4 2 = q11EdgeS003G024082P04LogH4 := by
  have hBridge1 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt2 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge6 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge8 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P04LogH4 = N3.frac (217031219128016836932700) (1891951430097830044800609) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8328703241944893376921 : Int) * (1 : Int) * (210216825566425560533401 : Int) = (757154840176808488811 : Int) * 210216825566425560533401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH5) = N3.frac (757154840176808488811) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1891951430097830044800609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 210216825566425560533401 + (757154840176808488811 : Int) * 9) * (1891951430097830044800609 : Int) = (217031219128016836932700 : Int) * 9 * 210216825566425560533401 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH5)) = N3.frac (217031219128016836932700) (1891951430097830044800609) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1891951430097830044800609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1891951430097830044800609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217031219128016836932700 : Int) * 1891951430097830044800609 = (217031219128016836932700 : Int) * 1891951430097830044800609 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH5)) = q11EdgeS003G024082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 4 1 q11EdgeS003G024082P04LogH5 q11EdgeS003G024082P04LogH4 q11EdgeS003G024082P04LogH5_exact hBridge32
theorem q11EdgeS003G024082P04LogH3_exact : hsum (q11EdgeS003G024082P04LogY ^ 2) 3 3 = q11EdgeS003G024082P04LogH3 := by
  have hBridge1 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt2 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge6 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge8 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P04LogH3 = N3.frac (410373144089508285399146507151570172155001158109) (2784040166327174444919073633061333794249107488463) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P04LogH4 = N3.frac (217031219128016836932700) (1891951430097830044800609) := rfl
  have hInt19 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1891951430097830044800609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (397720023761024920702724804723047684892729641209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8328703241944893376921 : Int) * (217031219128016836932700 : Int) * (397720023761024920702724804723047684892729641209 : Int) = (1807588618354766385203100346931783894610216700 : Int) * 210216825566425560533401 * 1891951430097830044800609 := rfl
  have hBridge23 : ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH4) = N3.frac (1807588618354766385203100346931783894610216700) (397720023761024920702724804723047684892729641209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (397720023761024920702724804723047684892729641209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2784040166327174444919073633061333794249107488463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 397720023761024920702724804723047684892729641209 + (1807588618354766385203100346931783894610216700 : Int) * 7) * (2784040166327174444919073633061333794249107488463 : Int) = (410373144089508285399146507151570172155001158109 : Int) * 7 * 397720023761024920702724804723047684892729641209 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH4)) = N3.frac (410373144089508285399146507151570172155001158109) (2784040166327174444919073633061333794249107488463) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2784040166327174444919073633061333794249107488463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2784040166327174444919073633061333794249107488463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (410373144089508285399146507151570172155001158109 : Int) * 2784040166327174444919073633061333794249107488463 = (410373144089508285399146507151570172155001158109 : Int) * 2784040166327174444919073633061333794249107488463 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH4)) = q11EdgeS003G024082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 3 2 q11EdgeS003G024082P04LogH4 q11EdgeS003G024082P04LogH3 q11EdgeS003G024082P04LogH4_exact hBridge32
theorem q11EdgeS003G024082P04LogH2_exact : hsum (q11EdgeS003G024082P04LogY ^ 2) 2 4 = q11EdgeS003G024082P04LogH2 := by
  have hBridge1 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt2 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge6 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge8 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P04LogH2 = N3.frac (602341466692649067374481018465546835637429715594721076311082891996664608) (2926260430073610173956988890117126169372649695057199929070582488668263315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P04LogH3 = N3.frac (410373144089508285399146507151570172155001158109) (2784040166327174444919073633061333794249107488463) := rfl
  have hInt19 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2784040166327174444919073633061333794249107488463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (585252086014722034791397778023425233874529939011439985814116497733652663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8328703241944893376921 : Int) * (410373144089508285399146507151570172155001158109 : Int) * (585252086014722034791397778023425233874529939011439985814116497733652663 : Int) = (3417876135585406516616648088424320352579955316656218099393278852602389 : Int) * 210216825566425560533401 * 2784040166327174444919073633061333794249107488463 := rfl
  have hBridge23 : ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH3) = N3.frac (3417876135585406516616648088424320352579955316656218099393278852602389) (585252086014722034791397778023425233874529939011439985814116497733652663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (585252086014722034791397778023425233874529939011439985814116497733652663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2926260430073610173956988890117126169372649695057199929070582488668263315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 585252086014722034791397778023425233874529939011439985814116497733652663 + (3417876135585406516616648088424320352579955316656218099393278852602389 : Int) * 5) * (2926260430073610173956988890117126169372649695057199929070582488668263315 : Int) = (602341466692649067374481018465546835637429715594721076311082891996664608 : Int) * 5 * 585252086014722034791397778023425233874529939011439985814116497733652663 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH3)) = N3.frac (602341466692649067374481018465546835637429715594721076311082891996664608) (2926260430073610173956988890117126169372649695057199929070582488668263315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2926260430073610173956988890117126169372649695057199929070582488668263315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2926260430073610173956988890117126169372649695057199929070582488668263315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (602341466692649067374481018465546835637429715594721076311082891996664608 : Int) * 2926260430073610173956988890117126169372649695057199929070582488668263315 = (602341466692649067374481018465546835637429715594721076311082891996664608 : Int) * 2926260430073610173956988890117126169372649695057199929070582488668263315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH3)) = q11EdgeS003G024082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 2 3 q11EdgeS003G024082P04LogH3 q11EdgeS003G024082P04LogH2 q11EdgeS003G024082P04LogH3_exact hBridge32
theorem q11EdgeS003G024082P04LogH1_exact : hsum (q11EdgeS003G024082P04LogY ^ 2) 1 5 = q11EdgeS003G024082P04LogH1 := by
  have hBridge1 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt2 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge6 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge8 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P04LogH1 = N3.frac (210066449456640092110204104210890545342693197009423775234178704192899363459679122828545671540073) (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P04LogH2 = N3.frac (602341466692649067374481018465546835637429715594721076311082891996664608) (2926260430073610173956988890117126169372649695057199929070582488668263315) := rfl
  have hInt19 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2926260430073610173956988890117126169372649695057199929070582488668263315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8328703241944893376921 : Int) * (602341466692649067374481018465546835637429715594721076311082891996664608 : Int) * (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 : Int) = (5016723326400908300840232641665635393648481080401798382316213020428944333156673673721764711968 : Int) * 210216825566425560533401 * 2926260430073610173956988890117126169372649695057199929070582488668263315 := rfl
  have hBridge23 : ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH2) = N3.frac (5016723326400908300840232641665635393648481080401798382316213020428944333156673673721764711968) (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 + (5016723326400908300840232641665635393648481080401798382316213020428944333156673673721764711968 : Int) * 3) * (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 : Int) = (210066449456640092110204104210890545342693197009423775234178704192899363459679122828545671540073 : Int) * 3 * 615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH2)) = N3.frac (210066449456640092110204104210890545342693197009423775234178704192899363459679122828545671540073) (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210066449456640092110204104210890545342693197009423775234178704192899363459679122828545671540073 : Int) * 615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 = (210066449456640092110204104210890545342693197009423775234178704192899363459679122828545671540073 : Int) * 615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH2)) = q11EdgeS003G024082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 1 4 q11EdgeS003G024082P04LogH2 q11EdgeS003G024082P04LogH1 q11EdgeS003G024082P04LogH2_exact hBridge32
theorem q11EdgeS003G024082P04LogH0_exact : hsum (q11EdgeS003G024082P04LogY ^ 2) 0 6 = q11EdgeS003G024082P04LogH0 := by
  have hBridge1 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt2 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge6 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge8 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082P04LogH0 = N3.frac (131064288649704842735544594499356683159993994874012466566119314405066225806972501935290767807161613801616645529198960548) (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082P04LogH1 = N3.frac (210066449456640092110204104210890545342693197009423775234178704192899363459679122828545671540073) (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315) := rfl
  have hInt19 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8328703241944893376921 : Int) * (210066449456640092110204104210890545342693197009423775234178704192899363459679122828545671540073 : Int) * (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 : Int) = (1749581118613371420933684674113273077402328448934607948450447676825948821016279104451472981864875117353370259744855233 : Int) * 210216825566425560533401 * 615149178390717551428091614707674729847134147787065930555587473517411257379567347464471720484315 := rfl
  have hBridge23 : ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH1) = N3.frac (1749581118613371420933684674113273077402328448934607948450447676825948821016279104451472981864875117353370259744855233) (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 + (1749581118613371420933684674113273077402328448934607948450447676825948821016279104451472981864875117353370259744855233 : Int) * 1) * (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 : Int) = (131064288649704842735544594499356683159993994874012466566119314405066225806972501935290767807161613801616645529198960548 : Int) * 1 * 129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH1)) = N3.frac (131064288649704842735544594499356683159993994874012466566119314405066225806972501935290767807161613801616645529198960548) (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131064288649704842735544594499356683159993994874012466566119314405066225806972501935290767807161613801616645529198960548 : Int) * 129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 = (131064288649704842735544594499356683159993994874012466566119314405066225806972501935290767807161613801616645529198960548 : Int) * 129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082P04LogY ^ 2) * q11EdgeS003G024082P04LogH1)) = q11EdgeS003G024082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 0 5 q11EdgeS003G024082P04LogH1 q11EdgeS003G024082P04LogH0 q11EdgeS003G024082P04LogH1_exact hBridge32
theorem q11EdgeS003G024082P04LogP0_exact : (q11EdgeS003G024082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P04LogP0 := by
  have hBridge1 : q11EdgeS003G024082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082P04LogP1_exact : (q11EdgeS003G024082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P04LogP1 := by
  have hBridge1 : q11EdgeS003G024082P04LogP1 = N3.frac (8328703241944893376921) (210216825566425560533401) := rfl
  have hBridge2 : q11EdgeS003G024082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt4 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge8 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge10 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8328703241944893376921 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 1 * 210216825566425560533401 := rfl
  have hBridge15 : (q11EdgeS003G024082P04LogP0 * (q11EdgeS003G024082P04LogY ^ 2)) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8328703241944893376921 : Int) * 210216825566425560533401 = (8328703241944893376921 : Int) * 210216825566425560533401 := rfl
  have hBridge19 : (q11EdgeS003G024082P04LogP0 * (q11EdgeS003G024082P04LogY ^ 2)) = q11EdgeS003G024082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 0 q11EdgeS003G024082P04LogP0 q11EdgeS003G024082P04LogP1 q11EdgeS003G024082P04LogP0_exact hBridge19
theorem q11EdgeS003G024082P04LogP2_exact : (q11EdgeS003G024082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P04LogP2 := by
  have hBridge1 : q11EdgeS003G024082P04LogP2 = N3.frac (69367297692383377143415558095671170975440241) (44191113751224991189191644969227520543636626801) := rfl
  have hBridge2 : q11EdgeS003G024082P04LogP1 = N3.frac (8328703241944893376921) (210216825566425560533401) := rfl
  have hBridge3 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt4 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge8 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge10 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge9.trans hBridge8
  have hInt11 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44191113751224991189191644969227520543636626801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8328703241944893376921 : Int) * (8328703241944893376921 : Int) * (44191113751224991189191644969227520543636626801 : Int) = (69367297692383377143415558095671170975440241 : Int) * 210216825566425560533401 * 210216825566425560533401 := rfl
  have hBridge15 : (q11EdgeS003G024082P04LogP1 * (q11EdgeS003G024082P04LogY ^ 2)) = N3.frac (69367297692383377143415558095671170975440241) (44191113751224991189191644969227520543636626801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44191113751224991189191644969227520543636626801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44191113751224991189191644969227520543636626801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69367297692383377143415558095671170975440241 : Int) * 44191113751224991189191644969227520543636626801 = (69367297692383377143415558095671170975440241 : Int) * 44191113751224991189191644969227520543636626801 := rfl
  have hBridge19 : (q11EdgeS003G024082P04LogP1 * (q11EdgeS003G024082P04LogY ^ 2)) = q11EdgeS003G024082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 1 q11EdgeS003G024082P04LogP1 q11EdgeS003G024082P04LogP2 q11EdgeS003G024082P04LogP1_exact hBridge19
theorem q11EdgeS003G024082P04LogP3_exact : (q11EdgeS003G024082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P04LogP3 := by
  have hBridge1 : q11EdgeS003G024082P04LogP3 = N3.frac (577739637175509954393330900411248522982442859353491171873124077961) (9289715651027333885577742508308337045627459349387936282763753932280201) := rfl
  have hBridge2 : q11EdgeS003G024082P04LogP2 = N3.frac (69367297692383377143415558095671170975440241) (44191113751224991189191644969227520543636626801) := rfl
  have hBridge3 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt4 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge8 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge10 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge9.trans hBridge8
  have hInt11 : (44191113751224991189191644969227520543636626801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9289715651027333885577742508308337045627459349387936282763753932280201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69367297692383377143415558095671170975440241 : Int) * (8328703241944893376921 : Int) * (9289715651027333885577742508308337045627459349387936282763753932280201 : Int) = (577739637175509954393330900411248522982442859353491171873124077961 : Int) * 44191113751224991189191644969227520543636626801 * 210216825566425560533401 := rfl
  have hBridge15 : (q11EdgeS003G024082P04LogP2 * (q11EdgeS003G024082P04LogY ^ 2)) = N3.frac (577739637175509954393330900411248522982442859353491171873124077961) (9289715651027333885577742508308337045627459349387936282763753932280201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9289715651027333885577742508308337045627459349387936282763753932280201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9289715651027333885577742508308337045627459349387936282763753932280201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (577739637175509954393330900411248522982442859353491171873124077961 : Int) * 9289715651027333885577742508308337045627459349387936282763753932280201 = (577739637175509954393330900411248522982442859353491171873124077961 : Int) * 9289715651027333885577742508308337045627459349387936282763753932280201 := rfl
  have hBridge19 : (q11EdgeS003G024082P04LogP2 * (q11EdgeS003G024082P04LogY ^ 2)) = q11EdgeS003G024082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 2 q11EdgeS003G024082P04LogP2 q11EdgeS003G024082P04LogP3 q11EdgeS003G024082P04LogP2_exact hBridge19
theorem q11EdgeS003G024082P04LogP4_exact : (q11EdgeS003G024082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P04LogP4 := by
  have hBridge1 : q11EdgeS003G024082P04LogP4 = N3.frac (4811821989143736199735378170207578940591296993329382999613019873150875194587603762138081) (1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601) := rfl
  have hBridge2 : q11EdgeS003G024082P04LogP3 = N3.frac (577739637175509954393330900411248522982442859353491171873124077961) (9289715651027333885577742508308337045627459349387936282763753932280201) := rfl
  have hBridge3 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt4 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge8 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge10 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge9.trans hBridge8
  have hInt11 : (9289715651027333885577742508308337045627459349387936282763753932280201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (577739637175509954393330900411248522982442859353491171873124077961 : Int) * (8328703241944893376921 : Int) * (1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601 : Int) = (4811821989143736199735378170207578940591296993329382999613019873150875194587603762138081 : Int) * 9289715651027333885577742508308337045627459349387936282763753932280201 * 210216825566425560533401 := rfl
  have hBridge15 : (q11EdgeS003G024082P04LogP3 * (q11EdgeS003G024082P04LogY ^ 2)) = N3.frac (4811821989143736199735378170207578940591296993329382999613019873150875194587603762138081) (1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4811821989143736199735378170207578940591296993329382999613019873150875194587603762138081 : Int) * 1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601 = (4811821989143736199735378170207578940591296993329382999613019873150875194587603762138081 : Int) * 1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601 := rfl
  have hBridge19 : (q11EdgeS003G024082P04LogP3 * (q11EdgeS003G024082P04LogY ^ 2)) = q11EdgeS003G024082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 3 q11EdgeS003G024082P04LogP3 q11EdgeS003G024082P04LogP4 q11EdgeS003G024082P04LogP3_exact hBridge19
theorem q11EdgeS003G024082P04LogP5_exact : (q11EdgeS003G024082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P04LogP5 := by
  have hBridge1 : q11EdgeS003G024082P04LogP5 = N3.frac (40076237400643161230049815807591265191106506905458981825937495076666817899288494635283722214992656399180628601) (410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001) := rfl
  have hBridge2 : q11EdgeS003G024082P04LogP4 = N3.frac (4811821989143736199735378170207578940591296993329382999613019873150875194587603762138081) (1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601) := rfl
  have hBridge3 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt4 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge8 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge10 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge9.trans hBridge8
  have hInt11 : (1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4811821989143736199735378170207578940591296993329382999613019873150875194587603762138081 : Int) * (8328703241944893376921 : Int) * (410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001 : Int) = (40076237400643161230049815807591265191106506905458981825937495076666817899288494635283722214992656399180628601 : Int) * 1952854534573706512470132110183094380467092532657352160493928487356861134538309039569751493601 * 210216825566425560533401 := rfl
  have hBridge15 : (q11EdgeS003G024082P04LogP4 * (q11EdgeS003G024082P04LogY ^ 2)) = N3.frac (40076237400643161230049815807591265191106506905458981825937495076666817899288494635283722214992656399180628601) (410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40076237400643161230049815807591265191106506905458981825937495076666817899288494635283722214992656399180628601 : Int) * 410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001 = (40076237400643161230049815807591265191106506905458981825937495076666817899288494635283722214992656399180628601 : Int) * 410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001 := rfl
  have hBridge19 : (q11EdgeS003G024082P04LogP4 * (q11EdgeS003G024082P04LogY ^ 2)) = q11EdgeS003G024082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 4 q11EdgeS003G024082P04LogP4 q11EdgeS003G024082P04LogP5 q11EdgeS003G024082P04LogP4_exact hBridge19
theorem q11EdgeS003G024082P04LogP6_exact : (q11EdgeS003G024082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P04LogP6 := by
  have hBridge1 : q11EdgeS003G024082P04LogP6 = N3.frac (333783088363689883712982843340104837399948205793012570252721256135416916064624418220544723145688864703722008253804020177246405917521) (86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401) := rfl
  have hBridge2 : q11EdgeS003G024082P04LogP5 = N3.frac (40076237400643161230049815807591265191106506905458981825937495076666817899288494635283722214992656399180628601) (410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001) := rfl
  have hBridge3 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hInt4 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge8 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge10 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge9.trans hBridge8
  have hInt11 : (410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40076237400643161230049815807591265191106506905458981825937495076666817899288494635283722214992656399180628601 : Int) * (8328703241944893376921 : Int) * (86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401 : Int) = (333783088363689883712982843340104837399948205793012570252721256135416916064624418220544723145688864703722008253804020177246405917521 : Int) * 410522881051084035919399713730931460579656083889136059103710688026159609479226104224886650239037265664327857998267001 * 210216825566425560533401 := rfl
  have hBridge15 : (q11EdgeS003G024082P04LogP5 * (q11EdgeS003G024082P04LogY ^ 2)) = N3.frac (333783088363689883712982843340104837399948205793012570252721256135416916064624418220544723145688864703722008253804020177246405917521) (86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (333783088363689883712982843340104837399948205793012570252721256135416916064624418220544723145688864703722008253804020177246405917521 : Int) * 86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401 = (333783088363689883712982843340104837399948205793012570252721256135416916064624418220544723145688864703722008253804020177246405917521 : Int) * 86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401 := rfl
  have hBridge19 : (q11EdgeS003G024082P04LogP5 * (q11EdgeS003G024082P04LogY ^ 2)) = q11EdgeS003G024082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04LogY ^ 2) 5 q11EdgeS003G024082P04LogP5 q11EdgeS003G024082P04LogP6 q11EdgeS003G024082P04LogP5_exact hBridge19
def q11EdgeS003G024082P04LogPositive : QI := ⟨((65955593 : Rat) / 67108864), ((135077054905 : Rat) / 137438953472)⟩
theorem q11EdgeS003G024082P04LogPositive_exact : logPos q11EdgeS003G024082P04LogArgument q11EdgeS003G024082P04LogK = q11EdgeS003G024082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082P04LogArgument q11EdgeS003G024082P04LogK q11EdgeS003G024082P04LogDown q11EdgeS003G024082P04LogUp q11EdgeS003G024082P04LogY q11EdgeS003G024082P04LogH0 q11EdgeS003G024082P04LogP6 q11EdgeS003G024082P04LogPositive
    q11EdgeS003G024082P04LogDown_exact q11EdgeS003G024082P04LogUp_exact q11EdgeS003G024082P04LogY_exact q11EdgeS003G024082P04LogH0_exact q11EdgeS003G024082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P04LogDown = N3.frac (183616177605) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G024082P04LogUp = N3.frac (734464710421) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082P04LogY = N3.frac (-91261729339) (458494084549) := rfl
  have hBridge7 : q11EdgeS003G024082P04LogH0 = N3.frac (131064288649704842735544594499356683159993994874012466566119314405066225806972501935290767807161613801616645529198960548) (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315) := rfl
  have hBridge8 : q11EdgeS003G024082P04LogP6 = N3.frac (333783088363689883712982843340104837399948205793012570252721256135416916064624418220544723145688864703722008253804020177246405917521) (86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183616177605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183616177604 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458494084549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458494084548 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91261729339 : Int) * 1 < (0 : Int) * 458494084549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91261729338 rfl
  have hBridge16 : q11EdgeS003G024082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G024082P04LogY) = N3.frac (91261729339) (458494084549) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91261729339) (458494084549))
  have hInt18 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91261729339 : Int) * (131064288649704842735544594499356683159993994874012466566119314405066225806972501935290767807161613801616645529198960548 : Int) * (59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935 : Int) = (-11961153636757933139968831137964797828168151193057479128668967618815397709966181330634159743882677744593585144922859959011715117772 : Int) * 458494084549 * 129314707531091471314610909825243410082591666425077858617668866728240276985956222830839294825296738684263275269454105315 := rfl
  have hBridge22 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0) = N3.frac (-11961153636757933139968831137964797828168151193057479128668967618815397709966181330634159743882677744593585144922859959011715117772) (59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11961153636757933139968831137964797828168151193057479128668967618815397709966181330634159743882677744593585144922859959011715117772 : Int) * (59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935 : Int) = (-23922307273515866279937662275929595656336302386114958257337935237630795419932362661268319487765355489187170289845719918023430235544 : Int) * 1 * 59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0)) = N3.frac (-23922307273515866279937662275929595656336302386114958257337935237630795419932362661268319487765355489187170289845719918023430235544) (59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39567497041655406023741864294093700477307532493012363235650837095935138695188372075394248347500719472182078868903182701746573873345695609313558481304149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91261729339 : Int) * (333783088363689883712982843340104837399948205793012570252721256135416916064624418220544723145688864703722008253804020177246405917521 : Int) * (39567497041655406023741864294093700477307532493012363235650837095935138695188372075394248347500719472182078868903182701746573873345695609313558481304149 : Int) = (30461621868182586562746624609255286394678677649700585043828570105642511725811834688333692532866545835297268343156186506565956303155329459848619 : Int) * 458494084549 * 86298816876942201850309142654660689492994230131350028266754411551986277653143951239768273906164375062466099256384939985378833855079176600401 := rfl
  have hBridge32 : ((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) = N3.frac (30461621868182586562746624609255286394678677649700585043828570105642511725811834688333692532866545835297268343156186506565956303155329459848619) (39567497041655406023741864294093700477307532493012363235650837095935138695188372075394248347500719472182078868903182701746573873345695609313558481304149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458494084549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91261729339 : Int) * (-91261729339 : Int) * (210216825566425560533401 : Int) = (8328703241944893376921 : Int) * 458494084549 * 458494084549 := rfl
  have hBridge37 : (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) = N3.frac (8328703241944893376921) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G024082P04LogY ^ 2) = (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogY) := pow_two q11EdgeS003G024082P04LogY
  have hBridge39 : (q11EdgeS003G024082P04LogY ^ 2) = N3.frac (8328703241944893376921) (210216825566425560533401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210216825566425560533401 - (8328703241944893376921 : Int) * 1) * (210216825566425560533401 : Int) = (201888122324480667156480 : Int) * 1 * 210216825566425560533401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2)) = N3.frac (201888122324480667156480) (210216825566425560533401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39567497041655406023741864294093700477307532493012363235650837095935138695188372075394248347500719472182078868903182701746573873345695609313558481304149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210216825566425560533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37999849257047658366361331128076302223281627305447242047221527972736010083162759071050937434886547381104377102616261837675526089269891142243145241067520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201888122324480667156480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30461621868182586562746624609255286394678677649700585043828570105642511725811834688333692532866545835297268343156186506565956303155329459848619 : Int) * 210216825566425560533401 * (37999849257047658366361331128076302223281627305447242047221527972736010083162759071050937434886547381104377102616261837675526089269891142243145241067520 : Int) = (30461621868182586562746624609255286394678677649700585043828570105642511725811834688333692532866545835297268343156186506565956303155329459848619 : Int) * 39567497041655406023741864294093700477307532493012363235650837095935138695188372075394248347500719472182078868903182701746573873345695609313558481304149 * (201888122324480667156480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2))) = N3.frac (30461621868182586562746624609255286394678677649700585043828570105642511725811834688333692532866545835297268343156186506565956303155329459848619) (37999849257047658366361331128076302223281627305447242047221527972736010083162759071050937434886547381104377102616261837675526089269891142243145241067520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37999849257047658366361331128076302223281627305447242047221527972736010083162759071050937434886547381104377102616261837675526089269891142243145241067520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18999924628523829183180665564038151111640813652723621023610763986368005041581379535525468717443273690552188551308130918837763044634945571121572620533760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30461621868182586562746624609255286394678677649700585043828570105642511725811834688333692532866545835297268343156186506565956303155329459848619 : Int) * (18999924628523829183180665564038151111640813652723621023610763986368005041581379535525468717443273690552188551308130918837763044634945571121572620533760 : Int) = (30461621868182586562746624609255286394678677649700585043828570105642511725811834688333692532866545835297268343156186506565956303155329459848619 : Int) * 1 * 37999849257047658366361331128076302223281627305447242047221527972736010083162759071050937434886547381104377102616261837675526089269891142243145241067520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2)))) = N3.frac (30461621868182586562746624609255286394678677649700585043828570105642511725811834688333692532866545835297268343156186506565956303155329459848619) (18999924628523829183180665564038151111640813652723621023610763986368005041581379535525468717443273690552188551308130918837763044634945571121572620533760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G024082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G024082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G024082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G024082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734464710421 : Int) * 274877906944 - (183616177605 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G024082P04LogUp - q11EdgeS003G024082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734464710420 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183616177605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (734464710420 : Int) = (1 : Int) * 1099511627776 * (183616177605 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G024082P04LogUp - q11EdgeS003G024082P04LogDown) / q11EdgeS003G024082P04LogDown) = N3.frac (1) (734464710420) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18999924628523829183180665564038151111640813652723621023610763986368005041581379535525468717443273690552188551308130918837763044634945571121572620533760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23922307273515866279937662275929595656336302386114958257337935237630795419932362661268319487765355489187170289845719918023430235544 : Int) * 18999924628523829183180665564038151111640813652723621023610763986368005041581379535525468717443273690552188551308130918837763044634945571121572620533760 - (30461621868182586562746624609255286394678677649700585043828570105642511725811834688333692532866545835297268343156186506565956303155329459848619 : Int) * 59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935) * (56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280 : Int) = (-22998236744334317054511965791641854782414012163572400099321403969011160579374345502630971484078244641308478641035782145789870068757307126597372146716929 : Int) * 59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935 * 18999924628523829183180665564038151111640813652723621023610763986368005041581379535525468717443273690552188551308130918837763044634945571121572620533760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2))))) = N3.frac (-22998236744334317054511965791641854782414012163572400099321403969011160579374345502630971484078244641308478641035782145789870068757307126597372146716929) (56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G024082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22998236744334317054511965791641854782414012163572400099321403969011160579374345502630971484078244641308478641035782145789870068757307126597372146716929 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280) * (5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000 : Int) = (5342505300363753658517746992242582441241855133759953571333454001700433660404654312987133823776150619332746732023170448940457726227148746316387970505516299929740011727 : Int) * 56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2))))) + ((q11EdgeS003G024082P04LogK : Rat) * L2.lo)) = N3.frac (5342505300363753658517746992242582441241855133759953571333454001700433660404654312987133823776150619332746732023170448940457726227148746316387970505516299929740011727) (5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18999924628523829183180665564038151111640813652723621023610763986368005041581379535525468717443273690552188551308130918837763044634945571121572620533760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11399954777114297509908399338422890666984488191634172614166458391820803024948827721315281230465964214331313130784878551302657826780967342672943572320256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23922307273515866279937662275929595656336302386114958257337935237630795419932362661268319487765355489187170289845719918023430235544 : Int) * 18999924628523829183180665564038151111640813652723621023610763986368005041581379535525468717443273690552188551308130918837763044634945571121572620533760 + (30461621868182586562746624609255286394678677649700585043828570105642511725811834688333692532866545835297268343156186506565956303155329459848619 : Int) * 59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935) * (11399954777114297509908399338422890666984488191634172614166458391820803024948827721315281230465964214331313130784878551302657826780967342672943572320256 : Int) = (-4599647312312917169083289283032421425376458759100066840223578741207947989103855029551992670815217888821840725850434417370550205872313861533079077525043 : Int) * 59290028448189460095174022668452966876912862578942452282957337646982810562386191316215515766261141090316565147168751319370760277935 * 18999924628523829183180665564038151111640813652723621023610763986368005041581379535525468717443273690552188551308130918837763044634945571121572620533760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2))))) = N3.frac (-4599647312312917169083289283032421425376458759100066840223578741207947989103855029551992670815217888821840725850434417370550205872313861533079077525043) (11399954777114297509908399338422890666984488191634172614166458391820803024948827721315281230465964214331313130784878551302657826780967342672943572320256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11399954777114297509908399338422890666984488191634172614166458391820803024948827721315281230465964214331313130784878551302657826780967342672943572320256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734464710420 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4599647312312917169083289283032421425376458759100066840223578741207947989103855029551992670815217888821840725850434417370550205872313861533079077525043 : Int) * 734464710420 + (1 : Int) * 11399954777114297509908399338422890666984488191634172614166458391820803024948827721315281230465964214331313130784878551302657826780967342672943572320256) * (56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280 : Int) = (-22998236561486978612452215295460569763136840646959225781394221309598949910210468819549795869298902446866121273083470698785964526074756578768668013784831 : Int) * 11399954777114297509908399338422890666984488191634172614166458391820803024948827721315281230465964214331313130784878551302657826780967342672943572320256 * 734464710420 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2))))) + ((q11EdgeS003G024082P04LogUp - q11EdgeS003G024082P04LogDown) / q11EdgeS003G024082P04LogDown)) = N3.frac (-22998236561486978612452215295460569763136840646959225781394221309598949910210468819549795869298902446866121273083470698785964526074756578768668013784831) (56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G024082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22998236561486978612452215295460569763136840646959225781394221309598949910210468819549795869298902446866121273083470698785964526074756578768668013784831 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280) * (5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000 : Int) = (5342505317801434708071975779088021207185025253045289419626474969310654797957444121927962494757446249945645575812935910780822055945776612426401046448500659044075018033 : Int) * 56999773885571487549541996692114453334922440958170863070832291959104015124744138606576406152329821071656565653924392756513289133904836713364717861601280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2))))) + ((q11EdgeS003G024082P04LogUp - q11EdgeS003G024082P04LogDown) / q11EdgeS003G024082P04LogDown)) + ((q11EdgeS003G024082P04LogK : Rat) * L2.hi)) = N3.frac (5342505317801434708071975779088021207185025253045289419626474969310654797957444121927962494757446249945645575812935910780822055945776612426401046448500659044075018033) (5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1080616435712 : Int) * 5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000 ≤ (5342505300363753658517746992242582441241855133759953571333454001700433660404654312987133823776150619332746732023170448940457726227148746316387970505516299929740011727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3637331826699383086571124669774884266689591898804259494319469886828720220717850672109872939579706732915447592919310930356349251014121605883504587049074726431098929152 rfl
  have hInt115 : (5342505300363753658517746992242582441241855133759953571333454001700433660404654312987133823776150619332746732023170448940457726227148746316387970505516299929740011727 : Int) * 1099511627776 < ((1080616435712 : Int)+1) * 5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1798590212863937793321414992787910736717165547310362914626785983904923799815152048396452415218593158714397611808280847112645760687923521352357940950925273568901070847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2))))) + ((q11EdgeS003G024082P04LogK : Rat) * L2.lo))) = N3.frac (1080616435712) 1099511627776 := root129_rdn_cert (1080616435712 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1080616439240 : Int)-1) * 5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000 < (5342505317801434708071975779088021207185025253045289419626474969310654797957444121927962494757446249945645575812935910780822055945776612426401046448500659044075018033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4073373720944852314329848473904557016159787816036298258487829455256583759331825943275440630640813231764782196066508627026640113714820067711807188159699205720383684607 rfl
  have hInt119 : (5342505317801434708071975779088021207185025253045289419626474969310654797957444121927962494757446249945645575812935910780822055945776612426401046448500659044075018033 : Int) * 1099511627776 ≤ (1080616439240 : Int) * 5435922039563320879892539662562795003406757446114622408946255870733644020533002720506325354798299891629845204727591777468995011702045127235862528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1362548318618468565562691188658237987246969630078324150458426415477060261201176777230884724157486659865063008661083150442354897987225059524055339840300794279616315392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2))))) + ((q11EdgeS003G024082P04LogUp - q11EdgeS003G024082P04LogDown) / q11EdgeS003G024082P04LogDown)) + ((q11EdgeS003G024082P04LogK : Rat) * L2.hi))) = N3.frac (1080616439240) 1099511627776 := root129_rup_cert (1080616439240 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G024082P04LogPositive.lo = N3.frac (65955593) (67108864) := rfl
  have hBridge122 : q11EdgeS003G024082P04LogPositive.hi = N3.frac (135077054905) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (67108864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1080616435712 : Int) * 67108864 = (65955593 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2))))) + ((q11EdgeS003G024082P04LogK : Rat) * L2.lo))) = q11EdgeS003G024082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1080616439240 : Int) * 137438953472 = (135077054905 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G024082P04LogY * q11EdgeS003G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082P04LogY) * q11EdgeS003G024082P04LogP6) / ((1 : Rat) - (q11EdgeS003G024082P04LogY ^ 2))))) + ((q11EdgeS003G024082P04LogUp - q11EdgeS003G024082P04LogDown) / q11EdgeS003G024082P04LogDown)) + ((q11EdgeS003G024082P04LogK : Rat) * L2.hi))) = q11EdgeS003G024082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G024082P04LogValue : QI := ⟨((65955593 : Rat) / 67108864), ((135077054905 : Rat) / 137438953472)⟩
theorem q11EdgeS003G024082P04LogValue_exact : logI q11EdgeS003G024082P04LogArgument = q11EdgeS003G024082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082P04LogArgument q11EdgeS003G024082P04LogK q11EdgeS003G024082P04LogPositive q11EdgeS003G024082P04LogValue q11EdgeS003G024082P04LogK_exact q11EdgeS003G024082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P04LogArgument = N3.frac (69899626876165036228577367557144180736382601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (69899626876165036228577367557144180736382601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69899626876165036228577367557144180736382600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P04LogPositive.lo = N3.frac (65955593) (67108864) := rfl
  have hBridge10 : q11EdgeS003G024082P04LogPositive.hi = N3.frac (135077054905) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G024082P04LogValue.lo = N3.frac (65955593) (67108864) := rfl
  have hBridge12 : q11EdgeS003G024082P04LogValue.hi = N3.frac (135077054905) (137438953472) := rfl
  have hInt13 : (67108864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67108864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (65955593 : Int) * 67108864 = (65955593 : Int) * 67108864 := rfl
  have hBridge16 : q11EdgeS003G024082P04LogPositive.lo = q11EdgeS003G024082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135077054905 : Int) * 137438953472 = (135077054905 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G024082P04LogPositive.hi = q11EdgeS003G024082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082P04AtanMagnitude : Rat := ((8178728888050633690051 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082P04AtanReduced : Rat := ((1734364624850000000000 : Rat) / 8178728888050633690051)
def q11EdgeS003G024082P04AtanRatio : Rat := ((-1241270388650633690051 : Rat) / 34449280177052534760204)
def q11EdgeS003G024082P04AtanDown : Rat := ((-619022017 : Rat) / 17179869184)
def q11EdgeS003G024082P04AtanUp : Rat := ((-39617409087 : Rat) / 1099511627776)
def q11EdgeS003G024082P04AtanIndex : Nat := 1
theorem q11EdgeS003G024082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082P04AtanArgument = q11EdgeS003G024082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082P04AtanArgument = N3.frac (8178728888050633690051) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (8178728888050633690051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8178728888050633690051 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082P04AtanMagnitude = N3.frac (8178728888050633690051) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8178728888050633690051 : Int) * 1734364624850000000000 = (8178728888050633690051 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082P04AtanArgument = q11EdgeS003G024082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082P04AtanMagnitude = q11EdgeS003G024082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G024082P04AtanMagnitude = N3.frac (8178728888050633690051) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (8178728888050633690051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6444364263200633690050 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8178728888050633690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8178728888050633690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (8178728888050633690051 : Int) = (1734364624850000000000 : Int) * 1 * (8178728888050633690051 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082P04AtanMagnitude) = N3.frac (1734364624850000000000) (8178728888050633690051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082P04AtanReduced = N3.frac (1734364624850000000000) (8178728888050633690051) := rfl
  have hInt14 : (8178728888050633690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8178728888050633690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 8178728888050633690051 = (1734364624850000000000 : Int) * 8178728888050633690051 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082P04AtanMagnitude) = q11EdgeS003G024082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082P04AtanIndex_exact : atIdx q11EdgeS003G024082P04AtanReduced = q11EdgeS003G024082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G024082P04AtanReduced = N3.frac (1734364624850000000000) (8178728888050633690051) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8178728888050633690051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8178728888050633690050 rfl
  have hInt12 : (1 : Int) * 8178728888050633690051 ≤ (1734364624850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5696188110749366309949 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8178728888050633690051 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8178728888050633690050 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1734364624850000000000 : Int) * 8 < (3 : Int) * 8178728888050633690051 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10661269665351901070152 rfl
  have hBridge25 : q11EdgeS003G024082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G024082P04AtanIndex]
theorem q11EdgeS003G024082P04AtanRatio_exact : (q11EdgeS003G024082P04AtanReduced - (q11EdgeS003G024082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082P04AtanReduced * ((q11EdgeS003G024082P04AtanIndex : Rat) / 4)) = q11EdgeS003G024082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G024082P04AtanReduced = N3.frac (1734364624850000000000) (8178728888050633690051) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G024082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G024082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8178728888050633690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32714915552202534760204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 4 - (1 : Int) * 8178728888050633690051) * (32714915552202534760204 : Int) = (-1241270388650633690051 : Int) * 8178728888050633690051 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082P04AtanReduced - ((q11EdgeS003G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1241270388650633690051) (32714915552202534760204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8178728888050633690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8178728888050633690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (1 : Int) * (8178728888050633690051 : Int) = (433591156212500000000 : Int) * 8178728888050633690051 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082P04AtanReduced * ((q11EdgeS003G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (433591156212500000000) (8178728888050633690051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8178728888050633690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8178728888050633690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8178728888050633690051 + (433591156212500000000 : Int) * 1) * (8178728888050633690051 : Int) = (8612320044263133690051 : Int) * 1 * 8178728888050633690051 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082P04AtanReduced * ((q11EdgeS003G024082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8612320044263133690051) (8178728888050633690051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32714915552202534760204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8178728888050633690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34449280177052534760204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8612320044263133690051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1241270388650633690051 : Int) * 8178728888050633690051 * (34449280177052534760204 : Int) = (-1241270388650633690051 : Int) * 32714915552202534760204 * (8612320044263133690051 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082P04AtanReduced - ((q11EdgeS003G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P04AtanReduced * ((q11EdgeS003G024082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1241270388650633690051) (34449280177052534760204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082P04AtanRatio = N3.frac (-1241270388650633690051) (34449280177052534760204) := rfl
  have hInt35 : (34449280177052534760204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34449280177052534760204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1241270388650633690051 : Int) * 34449280177052534760204 = (-1241270388650633690051 : Int) * 34449280177052534760204 := rfl
  have hBridge38 : ((q11EdgeS003G024082P04AtanReduced - ((q11EdgeS003G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082P04AtanReduced * ((q11EdgeS003G024082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082P04AtanDown_exact : rdn q11EdgeS003G024082P04AtanRatio = q11EdgeS003G024082P04AtanDown := by
  have hBridge1 : q11EdgeS003G024082P04AtanRatio = N3.frac (-1241270388650633690051) (34449280177052534760204) := rfl
  have hInt2 : 0 < (34449280177052534760204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-39617409088 : Int) * 34449280177052534760204 ≤ (-1241270388650633690051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26012934940461383877376 rfl
  have hInt4 : (-1241270388650633690051 : Int) * 1099511627776 < ((-39617409088 : Int)+1) * 34449280177052534760204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8436345236591150882827 rfl
  have hBridge5 : (rdn q11EdgeS003G024082P04AtanRatio) = N3.frac (-39617409088) 1099511627776 := root129_rdn_cert (-39617409088 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-39617409088 : Int) * 17179869184 = (-619022017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082P04AtanRatio) = q11EdgeS003G024082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082P04AtanUp_exact : rup q11EdgeS003G024082P04AtanRatio = q11EdgeS003G024082P04AtanUp := by
  have hBridge1 : q11EdgeS003G024082P04AtanRatio = N3.frac (-1241270388650633690051) (34449280177052534760204) := rfl
  have hInt2 : 0 < (34449280177052534760204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-39617409087 : Int)-1) * 34449280177052534760204 < (-1241270388650633690051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26012934940461383877375 rfl
  have hInt4 : (-1241270388650633690051 : Int) * 1099511627776 ≤ (-39617409087 : Int) * 34449280177052534760204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8436345236591150882828 rfl
  have hBridge5 : (rup q11EdgeS003G024082P04AtanRatio) = N3.frac (-39617409087) 1099511627776 := root129_rup_cert (-39617409087 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082P04AtanUp = N3.frac (-39617409087) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-39617409087 : Int) * 1099511627776 = (-39617409087 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082P04AtanRatio) = q11EdgeS003G024082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082P04AtanH0 : Rat := ((7757359586342125945158290501055110416976655438364916115324609859965107421196069937635353428983638051487813 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS003G024082P04AtanH1 : Rat := ((8757954446702616686710327911365642755748517124171038273522551520689748644012611056443 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS003G024082P04AtanH2 : Rat := ((17801222401464214612929828275606923662034772476217251028695800133 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS003G024082P04AtanH3 : Rat := ((8615417072452965555423271629278083170125119 : Rat) / (693 * 2 ^ 136))
def q11EdgeS003G024082P04AtanH4 : Rat := ((3243178262655104349815 : Rat) / (99 * 2 ^ 68))
def q11EdgeS003G024082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082P04AtanP1 : Rat := ((383188257530748289 : Rat) / (1 * 2 ^ 68))
def q11EdgeS003G024082P04AtanP2 : Rat := ((146833240709451072816978292276427521 : Rat) / (1 * 2 ^ 136))
def q11EdgeS003G024082P04AtanP3 : Rat := ((56264773655047491294384294851066462734676718803261569 : Rat) / (1 * 2 ^ 204))
def q11EdgeS003G024082P04AtanP4 : Rat := ((21560000577239599789706524050391092247131260258412856013160438366205441 : Rat) / (1 * 2 ^ 272))
def q11EdgeS003G024082P04AtanP5 : Rat := ((8261539053554369532004139423829440258386862859640673422641238623490454786059830233240449 : Rat) / (1 * 2 ^ 340))
def q11EdgeS003G024082P04AtanP6 : Rat := ((3165724754453726232883232900187115218011812855850290657960055138330997885865848330324427062130232232341761 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS003G024082P04AtanH6_exact : hsum (-q11EdgeS003G024082P04AtanDown ^ 2) 6 0 = q11EdgeS003G024082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge8 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (-383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082P04AtanH5_exact : hsum (-q11EdgeS003G024082P04AtanDown ^ 2) 5 1 = q11EdgeS003G024082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge8 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (-383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-383188257530748289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH6)) = q11EdgeS003G024082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P04AtanDown ^ 2) 5 0 q11EdgeS003G024082P04AtanH6 q11EdgeS003G024082P04AtanH5 q11EdgeS003G024082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5c5703cc4d29064c : q11EdgeS003G024082P04AtanH4 = N3.frac (3243178262655104349815) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanH4_exact : hsum (-q11EdgeS003G024082P04AtanDown ^ 2) 4 2 = q11EdgeS003G024082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge8 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (-383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P04AtanH4 = N3.frac (3243178262655104349815) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_5c5703cc4d29064c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-383188257530748289 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-383188257530748289 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH5) = N3.frac (-383188257530748289) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-383188257530748289 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3243178262655104349815 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH5)) = N3.frac (3243178262655104349815) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3243178262655104349815 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3243178262655104349815 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH5)) = q11EdgeS003G024082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P04AtanDown ^ 2) 4 1 q11EdgeS003G024082P04AtanH5 q11EdgeS003G024082P04AtanH4 q11EdgeS003G024082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f028db2e3e7ff32a : q11EdgeS003G024082P04AtanH3 = N3.frac (8615417072452965555423271629278083170125119) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanH3_exact : hsum (-q11EdgeS003G024082P04AtanDown ^ 2) 3 3 = q11EdgeS003G024082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge8 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (-383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P04AtanH3 = N3.frac (8615417072452965555423271629278083170125119) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_f028db2e3e7ff32a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P04AtanH4 = N3.frac (3243178262655104349815) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_5c5703cc4d29064c
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-383188257530748289 : Int) * (3243178262655104349815 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-1242747827328408941784917353235768716535 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH4) = N3.frac (-1242747827328408941784917353235768716535) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-1242747827328408941784917353235768716535 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8615417072452965555423271629278083170125119 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH4)) = N3.frac (8615417072452965555423271629278083170125119) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8615417072452965555423271629278083170125119 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8615417072452965555423271629278083170125119 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH4)) = q11EdgeS003G024082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P04AtanDown ^ 2) 3 2 q11EdgeS003G024082P04AtanH4 q11EdgeS003G024082P04AtanH3 q11EdgeS003G024082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_49c254445a00e43e : q11EdgeS003G024082P04AtanH2 = N3.frac (17801222401464214612929828275606923662034772476217251028695800133) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanH2_exact : hsum (-q11EdgeS003G024082P04AtanDown ^ 2) 2 4 = q11EdgeS003G024082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge8 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (-383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P04AtanH2 = N3.frac (17801222401464214612929828275606923662034772476217251028695800133) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_49c254445a00e43e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P04AtanH3 = N3.frac (8615417072452965555423271629278083170125119) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_f028db2e3e7ff32a
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-383188257530748289 : Int) * (8615417072452965555423271629278083170125119 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-3301326655893912455889480854377454946282863769271185825171391 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH3) = N3.frac (-3301326655893912455889480854377454946282863769271185825171391) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-3301326655893912455889480854377454946282863769271185825171391 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17801222401464214612929828275606923662034772476217251028695800133 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH3)) = N3.frac (17801222401464214612929828275606923662034772476217251028695800133) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17801222401464214612929828275606923662034772476217251028695800133 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17801222401464214612929828275606923662034772476217251028695800133 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH3)) = q11EdgeS003G024082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P04AtanDown ^ 2) 2 3 q11EdgeS003G024082P04AtanH3 q11EdgeS003G024082P04AtanH2 q11EdgeS003G024082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4af449272d16d411 : q11EdgeS003G024082P04AtanH1 = N3.frac (8757954446702616686710327911365642755748517124171038273522551520689748644012611056443) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanH1_exact : hsum (-q11EdgeS003G024082P04AtanDown ^ 2) 1 5 = q11EdgeS003G024082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge8 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (-383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P04AtanH1 = N3.frac (8757954446702616686710327911365642755748517124171038273522551520689748644012611056443) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_4af449272d16d411
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P04AtanH2 = N3.frac (17801222401464214612929828275606923662034772476217251028695800133) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_49c254445a00e43e
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-383188257530748289 : Int) * (17801222401464214612929828275606923662034772476217251028695800133 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-6821219393934394977088113560780436329529356708731832125273999811948424003075722437 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH2) = N3.frac (-6821219393934394977088113560780436329529356708731832125273999811948424003075722437) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-6821219393934394977088113560780436329529356708731832125273999811948424003075722437 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8757954446702616686710327911365642755748517124171038273522551520689748644012611056443 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH2)) = N3.frac (8757954446702616686710327911365642755748517124171038273522551520689748644012611056443) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8757954446702616686710327911365642755748517124171038273522551520689748644012611056443 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8757954446702616686710327911365642755748517124171038273522551520689748644012611056443 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH2)) = q11EdgeS003G024082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P04AtanDown ^ 2) 1 4 q11EdgeS003G024082P04AtanH2 q11EdgeS003G024082P04AtanH1 q11EdgeS003G024082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_508190e380ad60c3 : q11EdgeS003G024082P04AtanH0 = N3.frac (7757359586342125945158290501055110416976655438364916115324609859965107421196069937635353428983638051487813) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanH0_exact : hsum (-q11EdgeS003G024082P04AtanDown ^ 2) 0 6 = q11EdgeS003G024082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge8 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (-383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082P04AtanH0 = N3.frac (7757359586342125945158290501055110416976655438364916115324609859965107421196069937635353428983638051487813) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_508190e380ad60c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082P04AtanH1 = N3.frac (8757954446702616686710327911365642755748517124171038273522551520689748644012611056443) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_4af449272d16d411
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-383188257530748289 : Int) * (8757954446702616686710327911365642755748517124171038273522551520689748644012611056443 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-3355945303965644423247001114549006714846209553144523103852374874431412443187738109387085202480604676027 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH1) = N3.frac (-3355945303965644423247001114549006714846209553144523103852374874431412443187738109387085202480604676027) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-3355945303965644423247001114549006714846209553144523103852374874431412443187738109387085202480604676027 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7757359586342125945158290501055110416976655438364916115324609859965107421196069937635353428983638051487813 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH1)) = N3.frac (7757359586342125945158290501055110416976655438364916115324609859965107421196069937635353428983638051487813) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7757359586342125945158290501055110416976655438364916115324609859965107421196069937635353428983638051487813 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7757359586342125945158290501055110416976655438364916115324609859965107421196069937635353428983638051487813 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082P04AtanDown ^ 2)) * q11EdgeS003G024082P04AtanH1)) = q11EdgeS003G024082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082P04AtanDown ^ 2) 0 5 q11EdgeS003G024082P04AtanH1 q11EdgeS003G024082P04AtanH0 q11EdgeS003G024082P04AtanH1_exact hBridge33
theorem q11EdgeS003G024082P04AtanP0_exact : (q11EdgeS003G024082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G024082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_068616ac33dac5b1 : q11EdgeS003G024082P04AtanP1 = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanP1_exact : (q11EdgeS003G024082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G024082P04AtanP1 = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_068616ac33dac5b1
  have hBridge2 : q11EdgeS003G024082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge10 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (383188257530748289 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P04AtanP0 * (q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (383188257530748289 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (383188257530748289 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P04AtanP0 * (q11EdgeS003G024082P04AtanDown ^ 2)) = q11EdgeS003G024082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04AtanDown ^ 2) 0 q11EdgeS003G024082P04AtanP0 q11EdgeS003G024082P04AtanP1 q11EdgeS003G024082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94c80e03645e4b50 : q11EdgeS003G024082P04AtanP2 = N3.frac (146833240709451072816978292276427521) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanP2_exact : (q11EdgeS003G024082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G024082P04AtanP2 = N3.frac (146833240709451072816978292276427521) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_94c80e03645e4b50
  have hBridge2 : q11EdgeS003G024082P04AtanP1 = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_068616ac33dac5b1
  have hBridge3 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge10 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (383188257530748289 : Int) * (383188257530748289 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (146833240709451072816978292276427521 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P04AtanP1 * (q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (146833240709451072816978292276427521) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146833240709451072816978292276427521 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (146833240709451072816978292276427521 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P04AtanP1 * (q11EdgeS003G024082P04AtanDown ^ 2)) = q11EdgeS003G024082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04AtanDown ^ 2) 1 q11EdgeS003G024082P04AtanP1 q11EdgeS003G024082P04AtanP2 q11EdgeS003G024082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb54a0ff81052160 : q11EdgeS003G024082P04AtanP3 = N3.frac (56264773655047491294384294851066462734676718803261569) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanP3_exact : (q11EdgeS003G024082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G024082P04AtanP3 = N3.frac (56264773655047491294384294851066462734676718803261569) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_bb54a0ff81052160
  have hBridge2 : q11EdgeS003G024082P04AtanP2 = N3.frac (146833240709451072816978292276427521) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_94c80e03645e4b50
  have hBridge3 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge10 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146833240709451072816978292276427521 : Int) * (383188257530748289 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (56264773655047491294384294851066462734676718803261569 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P04AtanP2 * (q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (56264773655047491294384294851066462734676718803261569) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56264773655047491294384294851066462734676718803261569 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (56264773655047491294384294851066462734676718803261569 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P04AtanP2 * (q11EdgeS003G024082P04AtanDown ^ 2)) = q11EdgeS003G024082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04AtanDown ^ 2) 2 q11EdgeS003G024082P04AtanP2 q11EdgeS003G024082P04AtanP3 q11EdgeS003G024082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7e1b9b3785eda437 : q11EdgeS003G024082P04AtanP4 = N3.frac (21560000577239599789706524050391092247131260258412856013160438366205441) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanP4_exact : (q11EdgeS003G024082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G024082P04AtanP4 = N3.frac (21560000577239599789706524050391092247131260258412856013160438366205441) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_7e1b9b3785eda437
  have hBridge2 : q11EdgeS003G024082P04AtanP3 = N3.frac (56264773655047491294384294851066462734676718803261569) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_bb54a0ff81052160
  have hBridge3 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge10 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56264773655047491294384294851066462734676718803261569 : Int) * (383188257530748289 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (21560000577239599789706524050391092247131260258412856013160438366205441 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P04AtanP3 * (q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (21560000577239599789706524050391092247131260258412856013160438366205441) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21560000577239599789706524050391092247131260258412856013160438366205441 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (21560000577239599789706524050391092247131260258412856013160438366205441 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P04AtanP3 * (q11EdgeS003G024082P04AtanDown ^ 2)) = q11EdgeS003G024082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04AtanDown ^ 2) 3 q11EdgeS003G024082P04AtanP3 q11EdgeS003G024082P04AtanP4 q11EdgeS003G024082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c4013cf70f3b134 : q11EdgeS003G024082P04AtanP5 = N3.frac (8261539053554369532004139423829440258386862859640673422641238623490454786059830233240449) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanP5_exact : (q11EdgeS003G024082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G024082P04AtanP5 = N3.frac (8261539053554369532004139423829440258386862859640673422641238623490454786059830233240449) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_3c4013cf70f3b134
  have hBridge2 : q11EdgeS003G024082P04AtanP4 = N3.frac (21560000577239599789706524050391092247131260258412856013160438366205441) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_7e1b9b3785eda437
  have hBridge3 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge10 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21560000577239599789706524050391092247131260258412856013160438366205441 : Int) * (383188257530748289 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (8261539053554369532004139423829440258386862859640673422641238623490454786059830233240449 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P04AtanP4 * (q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (8261539053554369532004139423829440258386862859640673422641238623490454786059830233240449) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8261539053554369532004139423829440258386862859640673422641238623490454786059830233240449 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (8261539053554369532004139423829440258386862859640673422641238623490454786059830233240449 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P04AtanP4 * (q11EdgeS003G024082P04AtanDown ^ 2)) = q11EdgeS003G024082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04AtanDown ^ 2) 4 q11EdgeS003G024082P04AtanP4 q11EdgeS003G024082P04AtanP5 q11EdgeS003G024082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a991db60f2507964 : q11EdgeS003G024082P04AtanP6 = N3.frac (3165724754453726232883232900187115218011812855850290657960055138330997885865848330324427062130232232341761) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanP6_exact : (q11EdgeS003G024082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G024082P04AtanP6 = N3.frac (3165724754453726232883232900187115218011812855850290657960055138330997885865848330324427062130232232341761) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_a991db60f2507964
  have hBridge2 : q11EdgeS003G024082P04AtanP5 = N3.frac (8261539053554369532004139423829440258386862859640673422641238623490454786059830233240449) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_3c4013cf70f3b134
  have hBridge3 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-619022017 : Int) * (-619022017 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (383188257530748289 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082P04AtanDown ^ 2) = (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanDown) := pow_two q11EdgeS003G024082P04AtanDown
  have hBridge10 : (q11EdgeS003G024082P04AtanDown ^ 2) = N3.frac (383188257530748289) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8261539053554369532004139423829440258386862859640673422641238623490454786059830233240449 : Int) * (383188257530748289 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (3165724754453726232883232900187115218011812855850290657960055138330997885865848330324427062130232232341761 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082P04AtanP5 * (q11EdgeS003G024082P04AtanDown ^ 2)) = N3.frac (3165724754453726232883232900187115218011812855850290657960055138330997885865848330324427062130232232341761) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3165724754453726232883232900187115218011812855850290657960055138330997885865848330324427062130232232341761 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (3165724754453726232883232900187115218011812855850290657960055138330997885865848330324427062130232232341761 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082P04AtanP5 * (q11EdgeS003G024082P04AtanDown ^ 2)) = q11EdgeS003G024082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082P04AtanDown ^ 2) 5 q11EdgeS003G024082P04AtanP5 q11EdgeS003G024082P04AtanP6 q11EdgeS003G024082P04AtanP5_exact hBridge19
def q11EdgeS003G024082P04AtanSeries : QI := ⟨((-18424812491907562622081680464790970130620216156865028351972556076138084033648605899331954123574250247013800612724784475822008018020606793 : Rat) / (45045 * 2 ^ 442)), ((-18424812491442292825467583748319153467501542928741008926341671415281264021019147281272142185351187099024967284977825577417674348729195703 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS003G024082P04AtanShifted : QI := ⟨((10194664826955070437272920499292006908062573315333061979260975438598023422892905372674402692971035279667747923563320479364778198341933393716051034257671 : Rat) / (4295825958251953125 * 2 ^ 442)), ((10194664826999442022893537010586233988421411856323068264779824585678142324710472726519062852189960607302174703212888573855613940109457322790505538897657 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS003G024082P04AtanPositive : QI := ⟨((66439889924568945630973038128719501299030852968673527506810960282594189471308510648718336533828242188165283521391351769431221232966567787287507130398983 : Rat) / (4295825958251953125 * 2 ^ 442)), ((66439889924613317216837590004020900460150843202875887709168274875104588954431848027384843600879402684139233049327953003170879215159397231778047847810809 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS003G024082P04AtanValue : QI := ⟨((1497352214951 : Rat) / 1099511627776), ((1497352214953 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b84a158eeac5b033 : q11EdgeS003G024082P04AtanSeries.lo = N3.frac (-18424812491907562622081680464790970130620216156865028351972556076138084033648605899331954123574250247013800612724784475822008018020606793) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8c2931cdc49d7c5 : q11EdgeS003G024082P04AtanSeries.hi = N3.frac (-18424812491442292825467583748319153467501542928741008926341671415281264021019147281272142185351187099024967284977825577417674348729195703) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanSeries_exact : atser q11EdgeS003G024082P04AtanRatio = q11EdgeS003G024082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082P04AtanRatio q11EdgeS003G024082P04AtanDown q11EdgeS003G024082P04AtanUp q11EdgeS003G024082P04AtanH0 q11EdgeS003G024082P04AtanP6 q11EdgeS003G024082P04AtanSeries
    q11EdgeS003G024082P04AtanDown_exact q11EdgeS003G024082P04AtanUp_exact q11EdgeS003G024082P04AtanH0_exact q11EdgeS003G024082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P04AtanDown = N3.frac (-619022017) (17179869184) := rfl
  have hBridge5 : q11EdgeS003G024082P04AtanUp = N3.frac (-39617409087) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082P04AtanH0 = N3.frac (7757359586342125945158290501055110416976655438364916115324609859965107421196069937635353428983638051487813) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_508190e380ad60c3
  have hBridge7 : q11EdgeS003G024082P04AtanP6 = N3.frac (3165724754453726232883232900187115218011812855850290657960055138330997885865848330324427062130232232341761) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_a991db60f2507964
  have hInt8 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-619022017 : Int) * 1 < (0 : Int) * 17179869184 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619022016 rfl
  have hBridge11 : q11EdgeS003G024082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-619022017 : Int) * (7757359586342125945158290501055110416976655438364916115324609859965107421196069937635353428983638051487813 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (-4801976377731788454639916370235075078474600291370669555744044605253688345490459765268100690117317886629935854178821 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanH0) = N3.frac (-4801976377731788454639916370235075078474600291370669555744044605253688345490459765268100690117317886629935854178821) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G024082P04AtanDown) = N3.frac (619022017) (17179869184) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-619022017) (17179869184))
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (619022017 : Int) * (3165724754453726232883232900187115218011812855850290657960055138330997885865848330324427062130232232341761 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (1959653322768775345845190555354587739665067123854977173126690437160868324931413224853509104369240673142609527551937 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G024082P04AtanDown) * q11EdgeS003G024082P04AtanP6) = N3.frac (1959653322768775345845190555354587739665067123854977173126690437160868324931413224853509104369240673142609527551937) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1959653322768775345845190555354587739665067123854977173126690437160868324931413224853509104369240673142609527551937 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (1959653322768775345845190555354587739665067123854977173126690437160868324931413224853509104369240673142609527551937 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G024082P04AtanDown) * q11EdgeS003G024082P04AtanP6) / (13 : Rat)) = N3.frac (1959653322768775345845190555354587739665067123854977173126690437160868324931413224853509104369240673142609527551937) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-4801976377731788454639916370235075078474600291370669555744044605253688345490459765268100690117317886629935854178821 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (1959653322768775345845190555354587739665067123854977173126690437160868324931413224853509104369240673142609527551937 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-18424812491907562622081680464790970130620216156865028351972556076138084033648605899331954123574250247013800612724784475822008018020606793 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanH0) - (((-q11EdgeS003G024082P04AtanDown) * q11EdgeS003G024082P04AtanP6) / (13 : Rat))) = N3.frac (-18424812491907562622081680464790970130620216156865028351972556076138084033648605899331954123574250247013800612724784475822008018020606793) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-4801976377731788454639916370235075078474600291370669555744044605253688345490459765268100690117317886629935854178821 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (1959653322768775345845190555354587739665067123854977173126690437160868324931413224853509104369240673142609527551937 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-18424812491907562608501282938003356983913045608257735316093640907823092223880641169807136631799556598778982519445946610943723992085683383 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanH0) + (((-q11EdgeS003G024082P04AtanDown) * q11EdgeS003G024082P04AtanP6) / (13 : Rat))) = N3.frac (-18424812491907562608501282938003356983913045608257735316093640907823092223880641169807136631799556598778982519445946610943723992085683383) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-39617409087 : Int) * 17179869184 - (-619022017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge44 : (q11EdgeS003G024082P04AtanUp - q11EdgeS003G024082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-18424812491907562608501282938003356983913045608257735316093640907823092223880641169807136631799556598778982519445946610943723992085683383 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-18424812491442292825467583748319153467501542928741008926341671415281264021019147281272142185351187099024967284977825577417674348729195703 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanH0) + (((-q11EdgeS003G024082P04AtanDown) * q11EdgeS003G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P04AtanUp - q11EdgeS003G024082P04AtanDown)) = N3.frac (-18424812491442292825467583748319153467501542928741008926341671415281264021019147281272142185351187099024967284977825577417674348729195703) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G024082P04AtanSeries.lo = N3.frac (-18424812491907562622081680464790970130620216156865028351972556076138084033648605899331954123574250247013800612724784475822008018020606793) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b84a158eeac5b033
  have hBridge53 : q11EdgeS003G024082P04AtanSeries.hi = N3.frac (-18424812491442292825467583748319153467501542928741008926341671415281264021019147281272142185351187099024967284977825577417674348729195703) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e8c2931cdc49d7c5
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-18424812491907562622081680464790970130620216156865028351972556076138084033648605899331954123574250247013800612724784475822008018020606793 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (-18424812491907562622081680464790970130620216156865028351972556076138084033648605899331954123574250247013800612724784475822008018020606793 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanH0) - (((-q11EdgeS003G024082P04AtanDown) * q11EdgeS003G024082P04AtanP6) / (13 : Rat))) = q11EdgeS003G024082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-18424812491442292825467583748319153467501542928741008926341671415281264021019147281272142185351187099024967284977825577417674348729195703 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (-18424812491442292825467583748319153467501542928741008926341671415281264021019147281272142185351187099024967284977825577417674348729195703 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G024082P04AtanDown * q11EdgeS003G024082P04AtanH0) + (((-q11EdgeS003G024082P04AtanDown) * q11EdgeS003G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G024082P04AtanUp - q11EdgeS003G024082P04AtanDown)) = q11EdgeS003G024082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_970d00d6b991e5b9 : q11EdgeS003G024082P04AtanShifted.lo = N3.frac (10194664826955070437272920499292006908062573315333061979260975438598023422892905372674402692971035279667747923563320479364778198341933393716051034257671) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e967000075b40a79 : q11EdgeS003G024082P04AtanShifted.hi = N3.frac (10194664826999442022893537010586233988421411856323068264779824585678142324710472726519062852189960607302174703212888573855613940109457322790505538897657) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanShifted_exact : atanS q11EdgeS003G024082P04AtanReduced = q11EdgeS003G024082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082P04AtanReduced q11EdgeS003G024082P04AtanRatio q11EdgeS003G024082P04AtanIndex q11EdgeS003G024082P04AtanSeries q11EdgeS003G024082P04AtanShifted
    q11EdgeS003G024082P04AtanIndex_exact q11EdgeS003G024082P04AtanRatio_exact q11EdgeS003G024082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082P04AtanSeries.lo = N3.frac (-18424812491907562622081680464790970130620216156865028351972556076138084033648605899331954123574250247013800612724784475822008018020606793) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b84a158eeac5b033
  have hBridge9 : q11EdgeS003G024082P04AtanSeries.hi = N3.frac (-18424812491442292825467583748319153467501542928741008926341671415281264021019147281272142185351187099024967284977825577417674348729195703) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e8c2931cdc49d7c5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (-18424812491907562622081680464790970130620216156865028351972556076138084033648605899331954123574250247013800612724784475822008018020606793 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (10194664826955070437272920499292006908062573315333061979260975438598023422892905372674402692971035279667747923563320479364778198341933393716051034257671 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G024082P04AtanSeries.lo) = N3.frac (10194664826955070437272920499292006908062573315333061979260975438598023422892905372674402692971035279667747923563320479364778198341933393716051034257671) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (-18424812491442292825467583748319153467501542928741008926341671415281264021019147281272142185351187099024967284977825577417674348729195703 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (10194664826999442022893537010586233988421411856323068264779824585678142324710472726519062852189960607302174703212888573855613940109457322790505538897657 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G024082P04AtanSeries.hi) = N3.frac (10194664826999442022893537010586233988421411856323068264779824585678142324710472726519062852189960607302174703212888573855613940109457322790505538897657) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082P04AtanShifted.lo = N3.frac (10194664826955070437272920499292006908062573315333061979260975438598023422892905372674402692971035279667747923563320479364778198341933393716051034257671) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_970d00d6b991e5b9
  have hBridge21 : q11EdgeS003G024082P04AtanShifted.hi = N3.frac (10194664826999442022893537010586233988421411856323068264779824585678142324710472726519062852189960607302174703212888573855613940109457322790505538897657) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e967000075b40a79
  have hInt22 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10194664826955070437272920499292006908062573315333061979260975438598023422892905372674402692971035279667747923563320479364778198341933393716051034257671 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (10194664826955070437272920499292006908062573315333061979260975438598023422892905372674402692971035279667747923563320479364778198341933393716051034257671 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G024082P04AtanSeries.lo) = q11EdgeS003G024082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10194664826999442022893537010586233988421411856323068264779824585678142324710472726519062852189960607302174703212888573855613940109457322790505538897657 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (10194664826999442022893537010586233988421411856323068264779824585678142324710472726519062852189960607302174703212888573855613940109457322790505538897657 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G024082P04AtanSeries.hi) = q11EdgeS003G024082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4b43a296609d3ffb : q11EdgeS003G024082P04AtanPositive.lo = N3.frac (66439889924568945630973038128719501299030852968673527506810960282594189471308510648718336533828242188165283521391351769431221232966567787287507130398983) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20fdd7ab057f5338 : q11EdgeS003G024082P04AtanPositive.hi = N3.frac (66439889924613317216837590004020900460150843202875887709168274875104588954431848027384843600879402684139233049327953003170879215159397231778047847810809) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082P04AtanPositive_exact : atanP q11EdgeS003G024082P04AtanMagnitude = q11EdgeS003G024082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082P04AtanMagnitude q11EdgeS003G024082P04AtanReduced q11EdgeS003G024082P04AtanShifted q11EdgeS003G024082P04AtanPositive
    q11EdgeS003G024082P04AtanReduced_exact q11EdgeS003G024082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P04AtanMagnitude = N3.frac (8178728888050633690051) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (8178728888050633690051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6444364263200633690050 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082P04AtanShifted.lo = N3.frac (10194664826955070437272920499292006908062573315333061979260975438598023422892905372674402692971035279667747923563320479364778198341933393716051034257671) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_970d00d6b991e5b9
  have hBridge24 : q11EdgeS003G024082P04AtanShifted.hi = N3.frac (10194664826999442022893537010586233988421411856323068264779824585678142324710472726519062852189960607302174703212888573855613940109457322790505538897657) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_e967000075b40a79
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) - (10194664826999442022893537010586233988421411856323068264779824585678142324710472726519062852189960607302174703212888573855613940109457322790505538897657 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (66439889924568945630973038128719501299030852968673527506810960282594189471308510648718336533828242188165283521391351769431221232966567787287507130398983 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P04AtanShifted.hi) = N3.frac (66439889924568945630973038128719501299030852968673527506810960282594189471308510648718336533828242188165283521391351769431221232966567787287507130398983) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) - (10194664826955070437272920499292006908062573315333061979260975438598023422892905372674402692971035279667747923563320479364778198341933393716051034257671 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (66439889924613317216837590004020900460150843202875887709168274875104588954431848027384843600879402684139233049327953003170879215159397231778047847810809 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P04AtanShifted.lo) = N3.frac (66439889924613317216837590004020900460150843202875887709168274875104588954431848027384843600879402684139233049327953003170879215159397231778047847810809) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082P04AtanPositive.lo = N3.frac (66439889924568945630973038128719501299030852968673527506810960282594189471308510648718336533828242188165283521391351769431221232966567787287507130398983) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4b43a296609d3ffb
  have hBridge46 : q11EdgeS003G024082P04AtanPositive.hi = N3.frac (66439889924613317216837590004020900460150843202875887709168274875104588954431848027384843600879402684139233049327953003170879215159397231778047847810809) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_20fdd7ab057f5338
  have hInt47 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (66439889924568945630973038128719501299030852968673527506810960282594189471308510648718336533828242188165283521391351769431221232966567787287507130398983 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (66439889924568945630973038128719501299030852968673527506810960282594189471308510648718336533828242188165283521391351769431221232966567787287507130398983 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082P04AtanShifted.hi) = q11EdgeS003G024082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (66439889924613317216837590004020900460150843202875887709168274875104588954431848027384843600879402684139233049327953003170879215159397231778047847810809 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (66439889924613317216837590004020900460150843202875887709168274875104588954431848027384843600879402684139233049327953003170879215159397231778047847810809 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082P04AtanShifted.lo) = q11EdgeS003G024082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082P04AtanValue_exact : atanI q11EdgeS003G024082P04AtanArgument = q11EdgeS003G024082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082P04AtanArgument q11EdgeS003G024082P04AtanMagnitude q11EdgeS003G024082P04AtanPositive q11EdgeS003G024082P04AtanValue
    q11EdgeS003G024082P04AtanMagnitude_exact q11EdgeS003G024082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P04AtanArgument = N3.frac (8178728888050633690051) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (8178728888050633690051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8178728888050633690051 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082P04AtanPositive.lo = N3.frac (66439889924568945630973038128719501299030852968673527506810960282594189471308510648718336533828242188165283521391351769431221232966567787287507130398983) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4b43a296609d3ffb
  have hBridge10 : q11EdgeS003G024082P04AtanPositive.hi = N3.frac (66439889924613317216837590004020900460150843202875887709168274875104588954431848027384843600879402684139233049327953003170879215159397231778047847810809) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_20fdd7ab057f5338
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1497352214951 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) ≤ (66439889924568945630973038128719501299030852968673527506810960282594189471308510648718336533828242188165283521391351769431221232966567787287507130398983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17551630347620190632057932893021680650462231813911774309878902192245545993980742080477823797808163757261344505666481637106821232365484654192490664951808 rfl
  have hInt13 : (66439889924568945630973038128719501299030852968673527506810960282594189471308510648718336533828242188165283521391351769431221232966567787287507130398983 : Int) * 1099511627776 < ((1497352214951 : Int)+1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31235442453814225520172405749449102717230857272144341951275102772123835572466291587426725859598464092503103579394621446110421322002515345807509335048191 rfl
  have hBridge14 : (rdn q11EdgeS003G024082P04AtanPositive.lo) = N3.frac (1497352214951) 1099511627776 := root129_rdn_cert (1497352214951 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1497352214953 : Int)-1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) < (66439889924613317216837590004020900460150843202875887709168274875104588954431848027384843600879402684139233049327953003170879215159397231778047847810809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17551632147121759149262356503912250943829677802827378039952371124845886218769789958202327338546275860736105458706578360239103104933743890076121677430783 rfl
  have hInt17 : (66439889924613317216837590004020900460150843202875887709168274875104588954431848027384843600879402684139233049327953003170879215159397231778047847810809 : Int) * 1099511627776 ≤ (1497352214953 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31235440654312657002967982138558532423863411283228738221201633839523495347677243709702222318860351989028342626354524722978139449434256109923878322569216 rfl
  have hBridge18 : (rup q11EdgeS003G024082P04AtanPositive.hi) = N3.frac (1497352214953) 1099511627776 := root129_rup_cert (1497352214953 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082P04AtanValue.lo = N3.frac (1497352214951) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G024082P04AtanValue.hi = N3.frac (1497352214953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1497352214951 : Int) * 1099511627776 = (1497352214951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082P04AtanPositive.lo) = q11EdgeS003G024082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1497352214953 : Int) * 1099511627776 = (1497352214953 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082P04AtanPositive.hi) = q11EdgeS003G024082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082P04 : EV := ⟨⟨((-48307099371 : Rat) / 137438953472), ((-193228396073 : Rat) / 549755813888)⟩, ⟨((65955593 : Rat) / 134217728), ((135077054905 : Rat) / 274877906944)⟩, ⟨((1497352214951 : Rat) / 1099511627776), ((1497352214953 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082P04AtU_exact : edge q11EdgeS003G024082P04U q11EdgeS003G024082Y = q11EdgeS003G024082P04 := by
  refine q11Edge082_exact q11EdgeS003G024082P04U q11EdgeS003G024082Y q11EdgeS003G024082P04LogArgument q11EdgeS003G024082P04AtanArgument q11EdgeS003G024082P04LogValue q11EdgeS003G024082P04AtanValue q11EdgeS003G024082P04
    q11EdgeS003G024082P04LogArgument_exact q11EdgeS003G024082P04AtanArgument_exact q11EdgeS003G024082P04LogValue_exact q11EdgeS003G024082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082P04U = N3.frac (8178728888050633690051) (5114720186568947245000) := rfl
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
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (8178728888050633690051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8178728888050633690051 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082P04LogValue.lo = N3.frac (65955593) (67108864) := rfl
  have hBridge25 : q11EdgeS003G024082P04LogValue.hi = N3.frac (135077054905) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (67108864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (65955593 : Int) * (134217728 : Int) = (65955593 : Int) * 2 * 67108864 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.lo) = N3.frac (65955593) (134217728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (135077054905 : Int) * (274877906944 : Int) = (135077054905 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.hi) = N3.frac (135077054905) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082P04AtanValue.lo = N3.frac (1497352214951) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G024082P04AtanValue.hi = N3.frac (1497352214953) (1099511627776) := rfl
  have hInt38 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((65955593 : Int) * 1 - (1 : Int) * 134217728) * (134217728 : Int) = (-68262135 : Int) * 134217728 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.lo) - (1 : Rat)) = N3.frac (-68262135) (134217728) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137297224559404042915151872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8178728888050633690051 : Int) * (-68262135 : Int) * (137297224559404042915151872000 : Int) = (-111659499096902448757161903777 : Int) * 5114720186568947245000 * 134217728 := rfl
  have hBridge47 : (q11EdgeS003G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.lo) - (1 : Rat))) = N3.frac (-111659499096902448757161903777) (137297224559404042915151872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (1497352214951 : Int) * (8787022371801858746569719808 : Int) = (4057741738362199493956796875 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082P04AtanValue.lo) = N3.frac (4057741738362199493956796875) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137297224559404042915151872000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1098377796475232343321214976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-111659499096902448757161903777 : Int) * 8787022371801858746569719808 + (4057741738362199493956796875 : Int) * 137297224559404042915151872000) * (1098377796475232343321214976000 : Int) = (-386058275479944653312695620841 : Int) * 137297224559404042915151872000 * 8787022371801858746569719808 := rfl
  have hBridge57 : ((q11EdgeS003G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P04AtanValue.lo)) = N3.frac (-386058275479944653312695620841) (1098377796475232343321214976000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((135077054905 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-139800852039 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.hi) - (1 : Rat)) = N3.frac (-139800852039) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1405923579488297399451155169280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8178728888050633690051 : Int) * (-139800852039 : Int) * (1405923579488297399451155169280000 : Int) = (-1143393267145461635643008437363989 : Int) * 5114720186568947245000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1143393267145461635643008437363989) (1405923579488297399451155169280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1497352214953 : Int) * (8787022371801858746569719808 : Int) = (4057741738367619383409453125 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082P04AtanValue.hi) = N3.frac (4057741738367619383409453125) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1405923579488297399451155169280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1405923579488297399451155169280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1143393267145461635643008437363989 : Int) * 8787022371801858746569719808 + (4057741738367619383409453125 : Int) * 1405923579488297399451155169280000) * (1405923579488297399451155169280000 : Int) = (-494154589006642534297495937363989 : Int) * 1405923579488297399451155169280000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P04AtanValue.hi)) = N3.frac (-494154589006642534297495937363989) (1405923579488297399451155169280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1098377796475232343321214976000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-386456794968 : Int) * 1098377796475232343321214976000 ≤ (-386058275479944653312695620841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483125386819007347368220688384 rfl
  have hInt80 : (-386058275479944653312695620841 : Int) * 1099511627776 < ((-386456794968 : Int)+1) * 1098377796475232343321214976000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615252409656224995952994287615 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P04AtanValue.lo))) = N3.frac (-386456794968) 1099511627776 := root129_rdn_cert (-386456794968 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1405923579488297399451155169280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-386456792146 : Int)-1) * 1405923579488297399451155169280000 < (-494154589006642534297495937363989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1201372956618038401659075649601535 rfl
  have hInt84 : (-494154589006642534297495937363989 : Int) * 1099511627776 ≤ (-386456792146 : Int) * 1405923579488297399451155169280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204550622870258997792079519678464 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P04AtanValue.hi))) = N3.frac (-386456792146) 1099511627776 := root129_rup_cert (-386456792146 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082P04.g.lo = N3.frac (-48307099371) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-386456794968 : Int) * 137438953472 = (-48307099371 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P04AtanValue.lo))) = q11EdgeS003G024082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082P04.g.hi = N3.frac (-193228396073) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-386456792146 : Int) * 549755813888 = (-193228396073 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082P04AtanValue.hi))) = q11EdgeS003G024082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082P04.l.lo = N3.frac (65955593) (134217728) := rfl
  have hInt97 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (134217728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (65955593 : Int) * 134217728 = (65955593 : Int) * 134217728 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.lo) = q11EdgeS003G024082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082P04.l.hi = N3.frac (135077054905) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (135077054905 : Int) * 274877906944 = (135077054905 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082P04LogValue.hi) = q11EdgeS003G024082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082P04.a.lo = N3.frac (1497352214951) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1497352214951 : Int) * 1099511627776 = (1497352214951 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G024082P04AtanValue.lo = q11EdgeS003G024082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082P04.a.hi = N3.frac (1497352214953) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1497352214953 : Int) * 1099511627776 = (1497352214953 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082P04AtanValue.hi = q11EdgeS003G024082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082P04_exact : edge (q11EdgeS003G024082X - pinnedEdge 4) q11EdgeS003G024082Y = q11EdgeS003G024082P04 := by
  rw [q11EdgeS003G024082P04U_exact]
  exact q11EdgeS003G024082P04AtU_exact

end Li2Lean.P0.Q11Data
end
