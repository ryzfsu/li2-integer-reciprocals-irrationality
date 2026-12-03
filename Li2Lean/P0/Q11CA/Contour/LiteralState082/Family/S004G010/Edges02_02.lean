/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G010.Coordinates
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
def q11EdgeS004G010082P02U : Rat := ((143730121759308978229 : Rat) / 86133886866642605000)
def q11EdgeS004G010082P02LogArgument : Rat := ((23939551308552072092320258337167995976441 : Rat) / 7419046466755587434695464801186025000000)
def q11EdgeS004G010082P02AtanArgument : Rat := ((143730121759308978229 : Rat) / 57281789493750000000)
theorem q11EdgeS004G010082P02U_exact : q11EdgeS004G010082X - pinnedEdge 2 = q11EdgeS004G010082P02U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 32 - (16 : Int) * 86133886866642605000) * (86133886866642605000 : Int) = (143730121759308978229 : Int) * 86133886866642605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G010082X - pinnedEdge 2) = N3.frac (143730121759308978229) (86133886866642605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082P02U = N3.frac (143730121759308978229) (86133886866642605000) := rfl
  have hInt9 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143730121759308978229 : Int) * 86133886866642605000 = (143730121759308978229 : Int) * 86133886866642605000 := rfl
  have hBridge12 : (q11EdgeS004G010082X - pinnedEdge 2) = q11EdgeS004G010082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082P02LogArgument_exact : q11EdgeS004G010082P02U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082P02LogArgument := by
  have hBridge1 : q11EdgeS004G010082P02U = N3.frac (143730121759308978229) (86133886866642605000) := rfl
  have hInt2 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143730121759308978229 : Int) * (143730121759308978229 : Int) * (7419046466755587434695464801186025000000 : Int) = (20658347900945784211031195837167995976441 : Int) * 86133886866642605000 * 86133886866642605000 := rfl
  have hBridge6 : (q11EdgeS004G010082P02U * q11EdgeS004G010082P02U) = N3.frac (20658347900945784211031195837167995976441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02U ^ 2) = (q11EdgeS004G010082P02U * q11EdgeS004G010082P02U) := pow_two q11EdgeS004G010082P02U
  have hBridge8 : (q11EdgeS004G010082P02U ^ 2) = N3.frac (20658347900945784211031195837167995976441) (7419046466755587434695464801186025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt10 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456357898750000 : Int) * (11456357898750000 : Int) * (296761858670223497387818592047441 : Int) = (131248136304251515251562500000000 : Int) * 17226777373328521 * 17226777373328521 := rfl
  have hBridge14 : (q11EdgeS004G010082Y * q11EdgeS004G010082Y) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G010082Y ^ 2) = (q11EdgeS004G010082Y * q11EdgeS004G010082Y) := pow_two q11EdgeS004G010082Y
  have hBridge16 : (q11EdgeS004G010082Y ^ 2) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := hBridge15.trans hBridge14
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((20658347900945784211031195837167995976441 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 7419046466755587434695464801186025000000) * (7419046466755587434695464801186025000000 : Int) = (23939551308552072092320258337167995976441 : Int) * 7419046466755587434695464801186025000000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082P02U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (23939551308552072092320258337167995976441) (7419046466755587434695464801186025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082P02LogArgument = N3.frac (23939551308552072092320258337167995976441) (7419046466755587434695464801186025000000) := rfl
  have hInt23 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23939551308552072092320258337167995976441 : Int) * 7419046466755587434695464801186025000000 = (23939551308552072092320258337167995976441 : Int) * 7419046466755587434695464801186025000000 := rfl
  have hBridge26 : ((q11EdgeS004G010082P02U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082P02AtanArgument_exact : q11EdgeS004G010082P02U / q11EdgeS004G010082Y = q11EdgeS004G010082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G010082P02U = N3.frac (143730121759308978229) (86133886866642605000) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (143730121759308978229 : Int) * 17226777373328521 * (57281789493750000000 : Int) = (143730121759308978229 : Int) * 86133886866642605000 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082P02U / q11EdgeS004G010082Y) = N3.frac (143730121759308978229) (57281789493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082P02AtanArgument = N3.frac (143730121759308978229) (57281789493750000000) := rfl
  have hInt10 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (143730121759308978229 : Int) * 57281789493750000000 = (143730121759308978229 : Int) * 57281789493750000000 := rfl
  have hBridge13 : (q11EdgeS004G010082P02U / q11EdgeS004G010082Y) = q11EdgeS004G010082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082P02LogK : Int := 2
def q11EdgeS004G010082P02LogDown : Rat := ((443483794471 : Rat) / 549755813888)
def q11EdgeS004G010082P02LogUp : Rat := ((886967588943 : Rat) / 1099511627776)
def q11EdgeS004G010082P02LogY : Rat := ((-106272019417 : Rat) / 993239608359)
theorem q11EdgeS004G010082P02LogK_exact : logRed q11EdgeS004G010082P02LogArgument = q11EdgeS004G010082P02LogK := by
  have hBridge1 : q11EdgeS004G010082P02LogArgument = N3.frac (23939551308552072092320258337167995976441) (7419046466755587434695464801186025000000) := rfl
  have hInt2 : (7419046466755587434695464801186025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3029557906963811856374294215287383673161 : Int) * 23939551308552072092320258337167995976441 + (-9775684419955675540335307785333521521096 : Int) * 7419046466755587434695464801186025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082P02LogArgument.num = (23939551308552072092320258337167995976441 : Int) ∧ q11EdgeS004G010082P02LogArgument.den = (7419046466755587434695464801186025000000 : Nat) := N3.canonical hInt2 (3029557906963811856374294215287383673161) (-9775684419955675540335307785333521521096) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23939551308552072092320258337167995976441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23939551308552072092320258337167995976441 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23939551308552072092320258337167995976441 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7419046466755587434695464801186025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7419046466755587434695464801186025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7419046466755587434695464801186025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29676185867022349738781859204744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23939551308552072092320258337167995976441 : Int) * 1 * (29676185867022349738781859204744100000000 : Int) = (23939551308552072092320258337167995976441 : Int) * 7419046466755587434695464801186025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082P02LogArgument / pow2z (2 : Int)) = N3.frac (23939551308552072092320258337167995976441) (29676185867022349738781859204744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (29676185867022349738781859204744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29676185867022349738781859204744099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23939551308552072092320258337167995976441 : Int) * 3 ≤ (4 : Int) * 29676185867022349738781859204744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46886089542433182678166661807472412070677 rfl
  have hBridge42 : (q11EdgeS004G010082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29676185867022349738781859204744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29676185867022349738781859204744099999999 rfl
  have hInt45 : (2 : Int) * 29676185867022349738781859204744100000000 ≤ (23939551308552072092320258337167995976441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12466282191611516799397056602015787929323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G010082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23939551308552072092320258337167995976441 : Int) - (Nat.log2 7419046466755587434695464801186025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G010082P02LogDown_exact : rdn (q11EdgeS004G010082P02LogArgument / pow2z q11EdgeS004G010082P02LogK) = q11EdgeS004G010082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P02LogArgument = N3.frac (23939551308552072092320258337167995976441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29676185867022349738781859204744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23939551308552072092320258337167995976441 : Int) * 1 * (29676185867022349738781859204744100000000 : Int) = (23939551308552072092320258337167995976441 : Int) * 7419046466755587434695464801186025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P02LogArgument / pow2z q11EdgeS004G010082P02LogK) = N3.frac (23939551308552072092320258337167995976441) (29676185867022349738781859204744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29676185867022349738781859204744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (886967588942 : Int) * 29676185867022349738781859204744100000000 ≤ (23939551308552072092320258337167995976441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25690239249920222080434392928720257225216 rfl
  have hInt18 : (23939551308552072092320258337167995976441 : Int) * 1099511627776 < ((886967588942 : Int)+1) * 29676185867022349738781859204744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3985946617102127658347466276023842774783 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082P02LogArgument / pow2z q11EdgeS004G010082P02LogK)) = N3.frac (886967588942) 1099511627776 := root129_rdn_cert (886967588942 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P02LogDown = N3.frac (443483794471) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (886967588942 : Int) * 549755813888 = (443483794471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082P02LogArgument / pow2z q11EdgeS004G010082P02LogK)) = q11EdgeS004G010082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P02LogUp_exact : rup (q11EdgeS004G010082P02LogArgument / pow2z q11EdgeS004G010082P02LogK) = q11EdgeS004G010082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P02LogArgument = N3.frac (23939551308552072092320258337167995976441) (7419046466755587434695464801186025000000) := rfl
  have hInt10 : (7419046466755587434695464801186025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29676185867022349738781859204744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23939551308552072092320258337167995976441 : Int) * 1 * (29676185867022349738781859204744100000000 : Int) = (23939551308552072092320258337167995976441 : Int) * 7419046466755587434695464801186025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P02LogArgument / pow2z q11EdgeS004G010082P02LogK) = N3.frac (23939551308552072092320258337167995976441) (29676185867022349738781859204744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29676185867022349738781859204744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((886967588943 : Int)-1) * 29676185867022349738781859204744100000000 < (23939551308552072092320258337167995976441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25690239249920222080434392928720257225215 rfl
  have hInt18 : (23939551308552072092320258337167995976441 : Int) * 1099511627776 ≤ (886967588943 : Int) * 29676185867022349738781859204744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3985946617102127658347466276023842774784 rfl
  have hBridge19 : (rup (q11EdgeS004G010082P02LogArgument / pow2z q11EdgeS004G010082P02LogK)) = N3.frac (886967588943) 1099511627776 := root129_rup_cert (886967588943 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P02LogUp = N3.frac (886967588943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (886967588943 : Int) * 1099511627776 = (886967588943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082P02LogArgument / pow2z q11EdgeS004G010082P02LogK)) = q11EdgeS004G010082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P02LogY_exact : logCoordinate q11EdgeS004G010082P02LogDown = q11EdgeS004G010082P02LogY := by
  have hBridge1 : q11EdgeS004G010082P02LogDown = N3.frac (443483794471) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((443483794471 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-106272019417 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082P02LogDown - (1 : Rat)) = N3.frac (-106272019417) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((443483794471 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (993239608359 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082P02LogDown + (1 : Rat)) = N3.frac (993239608359) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-106272019417 : Int) * 549755813888 * (993239608359 : Int) = (-106272019417 : Int) * 549755813888 * (993239608359 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082P02LogDown - (1 : Rat)) / (q11EdgeS004G010082P02LogDown + (1 : Rat))) = N3.frac (-106272019417) (993239608359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082P02LogDown = ((q11EdgeS004G010082P02LogDown - (1 : Rat)) / (q11EdgeS004G010082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082P02LogDown = N3.frac (-106272019417) (993239608359) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt23 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-106272019417 : Int) * 993239608359 = (-106272019417 : Int) * 993239608359 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082P02LogDown = q11EdgeS004G010082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082P02LogH0 : Rat := ((120377500870512913375078929589839112093505018646978834467217637451290163922105101956764010157152692150194822354029627288004 : Rat) / 119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795)
def q11EdgeS004G010082P02LogH1 : Rat := ((40798837490065034992717920347837158966269824621738082419796212244703852666518680562215269906089881 : Rat) / 121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195)
def q11EdgeS004G010082P02LogH2 : Rat := ((24846324664721895176405167395438360439971347793313927270887195438021453344 : Rat) / 123215020831258783320465299478459733476397257577350111568623500136971309595)
def q11EdgeS004G010082P02LogH3 : Rat := ((3600586882052075186248130915584557927741091809565 : Rat) / 24979606370121268311754932188618050846456116230799)
def q11EdgeS004G010082P02LogH4 : Rat := ((405682140546045990910396 : Rat) / 3617258038581512243133897)
def q11EdgeS004G010082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P02LogP1 : Rat := ((11293742110967225019889 : Rat) / 986524919613139702672881)
def q11EdgeS004G010082P02LogP2 : Rat := ((127548610869034431974867497890679276445572321 : Rat) / 973231417017711752406036319037066916095692840161)
def q11EdgeS004G010082P02LogP3 : Rat := ((1440501117766986067119107672639417754093143173435926127405212892369 : Rat) / 960117045438380129769859476455530390725173435667663207028235066002373841)
def q11EdgeS004G010082P02LogP4 : Rat := ((16268648134620368436288652538148751942883949258420472409010566101109314746373885241327041 : Rat) / 947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921)
def q11EdgeS004G010082P02LogP5 : Rat := ((183733916526470447388203335895502741041848709512123016545230382037566806204323323694807357366569260795978518449 : Rat) / 934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401)
def q11EdgeS004G010082P02LogP6 : Rat := ((2075043470287936262405290776115539565790255829196077402096287253433630973502348207343349475587138598078018196399969537868050778432161 : Rat) / 921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281)
theorem q11EdgeS004G010082P02LogH6_exact : hsum (q11EdgeS004G010082P02LogY ^ 2) 6 0 = q11EdgeS004G010082P02LogH6 := by
  have hBridge1 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt2 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge6 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge8 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082P02LogH5_exact : hsum (q11EdgeS004G010082P02LogY ^ 2) 5 1 = q11EdgeS004G010082P02LogH5 := by
  have hBridge1 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt2 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge6 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge8 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11293742110967225019889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 986524919613139702672881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH6)) = q11EdgeS004G010082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 5 0 q11EdgeS004G010082P02LogH6 q11EdgeS004G010082P02LogH5 q11EdgeS004G010082P02LogH6_exact hBridge32
theorem q11EdgeS004G010082P02LogH4_exact : hsum (q11EdgeS004G010082P02LogY ^ 2) 4 2 = q11EdgeS004G010082P02LogH4 := by
  have hBridge1 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt2 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge6 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge8 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P02LogH4 = N3.frac (405682140546045990910396) (3617258038581512243133897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10851774115744536729401691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11293742110967225019889 : Int) * (1 : Int) * (10851774115744536729401691 : Int) = (11293742110967225019889 : Int) * 986524919613139702672881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH5) = N3.frac (11293742110967225019889) (10851774115744536729401691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10851774115744536729401691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3617258038581512243133897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10851774115744536729401691 + (11293742110967225019889 : Int) * 9) * (3617258038581512243133897 : Int) = (405682140546045990910396 : Int) * 9 * 10851774115744536729401691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH5)) = N3.frac (405682140546045990910396) (3617258038581512243133897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3617258038581512243133897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3617258038581512243133897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405682140546045990910396 : Int) * 3617258038581512243133897 = (405682140546045990910396 : Int) * 3617258038581512243133897 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH5)) = q11EdgeS004G010082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 4 1 q11EdgeS004G010082P02LogH5 q11EdgeS004G010082P02LogH4 q11EdgeS004G010082P02LogH5_exact hBridge32
theorem q11EdgeS004G010082P02LogH3_exact : hsum (q11EdgeS004G010082P02LogY ^ 2) 3 3 = q11EdgeS004G010082P02LogH3 := by
  have hBridge1 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt2 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge6 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge8 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P02LogH3 = N3.frac (3600586882052075186248130915584557927741091809565) (24979606370121268311754932188618050846456116230799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P02LogH4 = N3.frac (405682140546045990910396) (3617258038581512243133897) := rfl
  have hInt19 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3617258038581512243133897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3568515195731609758822133169802578692350873747257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11293742110967225019889 : Int) * (405682140546045990910396 : Int) * (3568515195731609758822133169802578692350873747257 : Int) = (4581669474352203917999677968854176484316866044 : Int) * 986524919613139702672881 * 3617258038581512243133897 := rfl
  have hBridge23 : ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH4) = N3.frac (4581669474352203917999677968854176484316866044) (3568515195731609758822133169802578692350873747257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3568515195731609758822133169802578692350873747257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24979606370121268311754932188618050846456116230799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3568515195731609758822133169802578692350873747257 + (4581669474352203917999677968854176484316866044 : Int) * 7) * (24979606370121268311754932188618050846456116230799 : Int) = (3600586882052075186248130915584557927741091809565 : Int) * 7 * 3568515195731609758822133169802578692350873747257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH4)) = N3.frac (3600586882052075186248130915584557927741091809565) (24979606370121268311754932188618050846456116230799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24979606370121268311754932188618050846456116230799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24979606370121268311754932188618050846456116230799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3600586882052075186248130915584557927741091809565 : Int) * 24979606370121268311754932188618050846456116230799 = (3600586882052075186248130915584557927741091809565 : Int) * 24979606370121268311754932188618050846456116230799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH4)) = q11EdgeS004G010082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 3 2 q11EdgeS004G010082P02LogH4 q11EdgeS004G010082P02LogH3 q11EdgeS004G010082P02LogH4_exact hBridge32
theorem q11EdgeS004G010082P02LogH2_exact : hsum (q11EdgeS004G010082P02LogY ^ 2) 2 4 = q11EdgeS004G010082P02LogH2 := by
  have hBridge1 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt2 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge6 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge8 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P02LogH2 = N3.frac (24846324664721895176405167395438360439971347793313927270887195438021453344) (123215020831258783320465299478459733476397257577350111568623500136971309595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P02LogH3 = N3.frac (3600586882052075186248130915584557927741091809565) (24979606370121268311754932188618050846456116230799) := rfl
  have hInt19 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24979606370121268311754932188618050846456116230799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24643004166251756664093059895691946695279451515470022313724700027394261919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11293742110967225019889 : Int) * (3600586882052075186248130915584557927741091809565 : Int) * (24643004166251756664093059895691946695279451515470022313724700027394261919 : Int) = (40664099694027702462421499949282748938379255568780991432499082125438285 : Int) * 986524919613139702672881 * 24979606370121268311754932188618050846456116230799 := rfl
  have hBridge23 : ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH3) = N3.frac (40664099694027702462421499949282748938379255568780991432499082125438285) (24643004166251756664093059895691946695279451515470022313724700027394261919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24643004166251756664093059895691946695279451515470022313724700027394261919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123215020831258783320465299478459733476397257577350111568623500136971309595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24643004166251756664093059895691946695279451515470022313724700027394261919 + (40664099694027702462421499949282748938379255568780991432499082125438285 : Int) * 5) * (123215020831258783320465299478459733476397257577350111568623500136971309595 : Int) = (24846324664721895176405167395438360439971347793313927270887195438021453344 : Int) * 5 * 24643004166251756664093059895691946695279451515470022313724700027394261919 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH3)) = N3.frac (24846324664721895176405167395438360439971347793313927270887195438021453344) (123215020831258783320465299478459733476397257577350111568623500136971309595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123215020831258783320465299478459733476397257577350111568623500136971309595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123215020831258783320465299478459733476397257577350111568623500136971309595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24846324664721895176405167395438360439971347793313927270887195438021453344 : Int) * 123215020831258783320465299478459733476397257577350111568623500136971309595 = (24846324664721895176405167395438360439971347793313927270887195438021453344 : Int) * 123215020831258783320465299478459733476397257577350111568623500136971309595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH3)) = q11EdgeS004G010082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 2 3 q11EdgeS004G010082P02LogH3 q11EdgeS004G010082P02LogH2 q11EdgeS004G010082P02LogH3_exact hBridge32
theorem q11EdgeS004G010082P02LogH1_exact : hsum (q11EdgeS004G010082P02LogY ^ 2) 1 5 = q11EdgeS004G010082P02LogH1 := by
  have hBridge1 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt2 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge6 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge8 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P02LogH1 = N3.frac (40798837490065034992717920347837158966269824621738082419796212244703852666518680562215269906089881) (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P02LogH2 = N3.frac (24846324664721895176405167395438360439971347793313927270887195438021453344) (123215020831258783320465299478459733476397257577350111568623500136971309595) := rfl
  have hInt19 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123215020831258783320465299478459733476397257577350111568623500136971309595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11293742110967225019889 : Int) * (24846324664721895176405167395438360439971347793313927270887195438021453344 : Int) * (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 : Int) = (280607983168733285860777103754113494407837780271229914528674295743987349812748846117459085558816 : Int) * 986524919613139702672881 * 123215020831258783320465299478459733476397257577350111568623500136971309595 := rfl
  have hBridge23 : ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH2) = N3.frac (280607983168733285860777103754113494407837780271229914528674295743987349812748846117459085558816) (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 + (280607983168733285860777103754113494407837780271229914528674295743987349812748846117459085558816 : Int) * 3) * (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 : Int) = (40798837490065034992717920347837158966269824621738082419796212244703852666518680562215269906089881 : Int) * 3 * 121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH2)) = N3.frac (40798837490065034992717920347837158966269824621738082419796212244703852666518680562215269906089881) (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40798837490065034992717920347837158966269824621738082419796212244703852666518680562215269906089881 : Int) * 121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 = (40798837490065034992717920347837158966269824621738082419796212244703852666518680562215269906089881 : Int) * 121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH2)) = q11EdgeS004G010082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 1 4 q11EdgeS004G010082P02LogH2 q11EdgeS004G010082P02LogH1 q11EdgeS004G010082P02LogH2_exact hBridge32
theorem q11EdgeS004G010082P02LogH0_exact : hsum (q11EdgeS004G010082P02LogY ^ 2) 0 6 = q11EdgeS004G010082P02LogH0 := by
  have hBridge1 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt2 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge6 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge8 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P02LogH0 = N3.frac (120377500870512913375078929589839112093505018646978834467217637451290163922105101956764010157152692150194822354029627288004) (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P02LogH1 = N3.frac (40798837490065034992717920347837158966269824621738082419796212244703852666518680562215269906089881) (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195) := rfl
  have hInt19 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11293742110967225019889 : Int) * (40798837490065034992717920347837158966269824621738082419796212244703852666518680562215269906089881 : Int) * (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 : Int) = (460771549040055848738658152694729441118729101832121788615004338516745637974808358997417525114601736631406198312446643209 : Int) * 986524919613139702672881 * 121554688520688905120571429732249136415585960524400557515802613846879595950117795148293432461593195 := rfl
  have hBridge23 : ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH1) = N3.frac (460771549040055848738658152694729441118729101832121788615004338516745637974808358997417525114601736631406198312446643209) (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 + (460771549040055848738658152694729441118729101832121788615004338516745637974808358997417525114601736631406198312446643209 : Int) * 1) * (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 : Int) = (120377500870512913375078929589839112093505018646978834467217637451290163922105101956764010157152692150194822354029627288004 : Int) * 1 * 119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH1)) = N3.frac (120377500870512913375078929589839112093505018646978834467217637451290163922105101956764010157152692150194822354029627288004) (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (120377500870512913375078929589839112093505018646978834467217637451290163922105101956764010157152692150194822354029627288004 : Int) * 119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 = (120377500870512913375078929589839112093505018646978834467217637451290163922105101956764010157152692150194822354029627288004 : Int) * 119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P02LogY ^ 2) * q11EdgeS004G010082P02LogH1)) = q11EdgeS004G010082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 0 5 q11EdgeS004G010082P02LogH1 q11EdgeS004G010082P02LogH0 q11EdgeS004G010082P02LogH1_exact hBridge32
theorem q11EdgeS004G010082P02LogP0_exact : (q11EdgeS004G010082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P02LogP0 := by
  have hBridge1 : q11EdgeS004G010082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082P02LogP1_exact : (q11EdgeS004G010082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P02LogP1 := by
  have hBridge1 : q11EdgeS004G010082P02LogP1 = N3.frac (11293742110967225019889) (986524919613139702672881) := rfl
  have hBridge2 : q11EdgeS004G010082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt4 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge8 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge10 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11293742110967225019889 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 1 * 986524919613139702672881 := rfl
  have hBridge15 : (q11EdgeS004G010082P02LogP0 * (q11EdgeS004G010082P02LogY ^ 2)) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11293742110967225019889 : Int) * 986524919613139702672881 = (11293742110967225019889 : Int) * 986524919613139702672881 := rfl
  have hBridge19 : (q11EdgeS004G010082P02LogP0 * (q11EdgeS004G010082P02LogY ^ 2)) = q11EdgeS004G010082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 0 q11EdgeS004G010082P02LogP0 q11EdgeS004G010082P02LogP1 q11EdgeS004G010082P02LogP0_exact hBridge19
theorem q11EdgeS004G010082P02LogP2_exact : (q11EdgeS004G010082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P02LogP2 := by
  have hBridge1 : q11EdgeS004G010082P02LogP2 = N3.frac (127548610869034431974867497890679276445572321) (973231417017711752406036319037066916095692840161) := rfl
  have hBridge2 : q11EdgeS004G010082P02LogP1 = N3.frac (11293742110967225019889) (986524919613139702672881) := rfl
  have hBridge3 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt4 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge8 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge10 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge9.trans hBridge8
  have hInt11 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (973231417017711752406036319037066916095692840161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11293742110967225019889 : Int) * (11293742110967225019889 : Int) * (973231417017711752406036319037066916095692840161 : Int) = (127548610869034431974867497890679276445572321 : Int) * 986524919613139702672881 * 986524919613139702672881 := rfl
  have hBridge15 : (q11EdgeS004G010082P02LogP1 * (q11EdgeS004G010082P02LogY ^ 2)) = N3.frac (127548610869034431974867497890679276445572321) (973231417017711752406036319037066916095692840161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (973231417017711752406036319037066916095692840161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (973231417017711752406036319037066916095692840161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127548610869034431974867497890679276445572321 : Int) * 973231417017711752406036319037066916095692840161 = (127548610869034431974867497890679276445572321 : Int) * 973231417017711752406036319037066916095692840161 := rfl
  have hBridge19 : (q11EdgeS004G010082P02LogP1 * (q11EdgeS004G010082P02LogY ^ 2)) = q11EdgeS004G010082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 1 q11EdgeS004G010082P02LogP1 q11EdgeS004G010082P02LogP2 q11EdgeS004G010082P02LogP1_exact hBridge19
theorem q11EdgeS004G010082P02LogP3_exact : (q11EdgeS004G010082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P02LogP3 := by
  have hBridge1 : q11EdgeS004G010082P02LogP3 = N3.frac (1440501117766986067119107672639417754093143173435926127405212892369) (960117045438380129769859476455530390725173435667663207028235066002373841) := rfl
  have hBridge2 : q11EdgeS004G010082P02LogP2 = N3.frac (127548610869034431974867497890679276445572321) (973231417017711752406036319037066916095692840161) := rfl
  have hBridge3 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt4 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge8 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge10 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge9.trans hBridge8
  have hInt11 : (973231417017711752406036319037066916095692840161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (960117045438380129769859476455530390725173435667663207028235066002373841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127548610869034431974867497890679276445572321 : Int) * (11293742110967225019889 : Int) * (960117045438380129769859476455530390725173435667663207028235066002373841 : Int) = (1440501117766986067119107672639417754093143173435926127405212892369 : Int) * 973231417017711752406036319037066916095692840161 * 986524919613139702672881 := rfl
  have hBridge15 : (q11EdgeS004G010082P02LogP2 * (q11EdgeS004G010082P02LogY ^ 2)) = N3.frac (1440501117766986067119107672639417754093143173435926127405212892369) (960117045438380129769859476455530390725173435667663207028235066002373841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (960117045438380129769859476455530390725173435667663207028235066002373841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (960117045438380129769859476455530390725173435667663207028235066002373841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1440501117766986067119107672639417754093143173435926127405212892369 : Int) * 960117045438380129769859476455530390725173435667663207028235066002373841 = (1440501117766986067119107672639417754093143173435926127405212892369 : Int) * 960117045438380129769859476455530390725173435667663207028235066002373841 := rfl
  have hBridge19 : (q11EdgeS004G010082P02LogP2 * (q11EdgeS004G010082P02LogY ^ 2)) = q11EdgeS004G010082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 2 q11EdgeS004G010082P02LogP2 q11EdgeS004G010082P02LogP3 q11EdgeS004G010082P02LogP2_exact hBridge19
theorem q11EdgeS004G010082P02LogP4_exact : (q11EdgeS004G010082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P02LogP4 := by
  have hBridge1 : q11EdgeS004G010082P02LogP4 = N3.frac (16268648134620368436288652538148751942883949258420472409010566101109314746373885241327041) (947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921) := rfl
  have hBridge2 : q11EdgeS004G010082P02LogP3 = N3.frac (1440501117766986067119107672639417754093143173435926127405212892369) (960117045438380129769859476455530390725173435667663207028235066002373841) := rfl
  have hBridge3 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt4 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge8 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge10 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge9.trans hBridge8
  have hInt11 : (960117045438380129769859476455530390725173435667663207028235066002373841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1440501117766986067119107672639417754093143173435926127405212892369 : Int) * (11293742110967225019889 : Int) * (947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921 : Int) = (16268648134620368436288652538148751942883949258420472409010566101109314746373885241327041 : Int) * 960117045438380129769859476455530390725173435667663207028235066002373841 * 986524919613139702672881 := rfl
  have hBridge15 : (q11EdgeS004G010082P02LogP3 * (q11EdgeS004G010082P02LogY ^ 2)) = N3.frac (16268648134620368436288652538148751942883949258420472409010566101109314746373885241327041) (947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16268648134620368436288652538148751942883949258420472409010566101109314746373885241327041 : Int) * 947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921 = (16268648134620368436288652538148751942883949258420472409010566101109314746373885241327041 : Int) * 947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921 := rfl
  have hBridge19 : (q11EdgeS004G010082P02LogP3 * (q11EdgeS004G010082P02LogY ^ 2)) = q11EdgeS004G010082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 3 q11EdgeS004G010082P02LogP3 q11EdgeS004G010082P02LogP4 q11EdgeS004G010082P02LogP3_exact hBridge19
theorem q11EdgeS004G010082P02LogP5_exact : (q11EdgeS004G010082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P02LogP5 := by
  have hBridge1 : q11EdgeS004G010082P02LogP5 = N3.frac (183733916526470447388203335895502741041848709512123016545230382037566806204323323694807357366569260795978518449) (934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401) := rfl
  have hBridge2 : q11EdgeS004G010082P02LogP4 = N3.frac (16268648134620368436288652538148751942883949258420472409010566101109314746373885241327041) (947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921) := rfl
  have hBridge3 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt4 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge8 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge10 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge9.trans hBridge8
  have hInt11 : (947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16268648134620368436288652538148751942883949258420472409010566101109314746373885241327041 : Int) * (11293742110967225019889 : Int) * (934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401 : Int) = (183733916526470447388203335895502741041848709512123016545230382037566806204323323694807357366569260795978518449 : Int) * 947179391070303156783673478433110153887682809281043305317942445560100747663255546610078694505921 * 986524919613139702672881 := rfl
  have hBridge15 : (q11EdgeS004G010082P02LogP4 * (q11EdgeS004G010082P02LogY ^ 2)) = N3.frac (183733916526470447388203335895502741041848709512123016545230382037566806204323323694807357366569260795978518449) (934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183733916526470447388203335895502741041848709512123016545230382037566806204323323694807357366569260795978518449 : Int) * 934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401 = (183733916526470447388203335895502741041848709512123016545230382037566806204323323694807357366569260795978518449 : Int) * 934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401 := rfl
  have hBridge19 : (q11EdgeS004G010082P02LogP4 * (q11EdgeS004G010082P02LogY ^ 2)) = q11EdgeS004G010082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 4 q11EdgeS004G010082P02LogP4 q11EdgeS004G010082P02LogP5 q11EdgeS004G010082P02LogP4_exact hBridge19
theorem q11EdgeS004G010082P02LogP6_exact : (q11EdgeS004G010082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P02LogP6 := by
  have hBridge1 : q11EdgeS004G010082P02LogP6 = N3.frac (2075043470287936262405290776115539565790255829196077402096287253433630973502348207343349475587138598078018196399969537868050778432161) (921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281) := rfl
  have hBridge2 : q11EdgeS004G010082P02LogP5 = N3.frac (183733916526470447388203335895502741041848709512123016545230382037566806204323323694807357366569260795978518449) (934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401) := rfl
  have hBridge3 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hInt4 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge8 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge10 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge9.trans hBridge8
  have hInt11 : (934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183733916526470447388203335895502741041848709512123016545230382037566806204323323694807357366569260795978518449 : Int) * (11293742110967225019889 : Int) * (921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281 : Int) = (2075043470287936262405290776115539565790255829196077402096287253433630973502348207343349475587138598078018196399969537868050778432161 : Int) * 934416072634853435270183933276449734953659399053091267625475063216416246369846443618960462067829275949844801213380628401 * 986524919613139702672881 := rfl
  have hBridge15 : (q11EdgeS004G010082P02LogP5 * (q11EdgeS004G010082P02LogY ^ 2)) = N3.frac (2075043470287936262405290776115539565790255829196077402096287253433630973502348207343349475587138598078018196399969537868050778432161) (921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2075043470287936262405290776115539565790255829196077402096287253433630973502348207343349475587138598078018196399969537868050778432161 : Int) * 921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281 = (2075043470287936262405290776115539565790255829196077402096287253433630973502348207343349475587138598078018196399969537868050778432161 : Int) * 921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281 := rfl
  have hBridge19 : (q11EdgeS004G010082P02LogP5 * (q11EdgeS004G010082P02LogY ^ 2)) = q11EdgeS004G010082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02LogY ^ 2) 5 q11EdgeS004G010082P02LogP5 q11EdgeS004G010082P02LogP6 q11EdgeS004G010082P02LogP5_exact hBridge19
def q11EdgeS004G010082P02LogPositive : QI := ⟨((1288057439959 : Rat) / 1099511627776), ((644028719981 : Rat) / 549755813888)⟩
theorem q11EdgeS004G010082P02LogPositive_exact : logPos q11EdgeS004G010082P02LogArgument q11EdgeS004G010082P02LogK = q11EdgeS004G010082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082P02LogArgument q11EdgeS004G010082P02LogK q11EdgeS004G010082P02LogDown q11EdgeS004G010082P02LogUp q11EdgeS004G010082P02LogY q11EdgeS004G010082P02LogH0 q11EdgeS004G010082P02LogP6 q11EdgeS004G010082P02LogPositive
    q11EdgeS004G010082P02LogDown_exact q11EdgeS004G010082P02LogUp_exact q11EdgeS004G010082P02LogY_exact q11EdgeS004G010082P02LogH0_exact q11EdgeS004G010082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P02LogDown = N3.frac (443483794471) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G010082P02LogUp = N3.frac (886967588943) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082P02LogY = N3.frac (-106272019417) (993239608359) := rfl
  have hBridge7 : q11EdgeS004G010082P02LogH0 = N3.frac (120377500870512913375078929589839112093505018646978834467217637451290163922105101956764010157152692150194822354029627288004) (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795) := rfl
  have hBridge8 : q11EdgeS004G010082P02LogP6 = N3.frac (2075043470287936262405290776115539565790255829196077402096287253433630973502348207343349475587138598078018196399969537868050778432161) (921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (443483794471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 443483794470 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (993239608359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993239608358 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-106272019417 : Int) * 1 < (0 : Int) * 993239608359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106272019416 rfl
  have hBridge16 : q11EdgeS004G010082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G010082P02LogY) = N3.frac (106272019417) (993239608359) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-106272019417) (993239608359))
  have hInt18 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-106272019417 : Int) * (120377500870512913375078929589839112093505018646978834467217637451290163922105101956764010157152692150194822354029627288004 : Int) * (119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405 : Int) = (-12792760109881082732945627009278957966307004861238681764888181617188374692031066270663989581907716121619327641540302199344034139173668 : Int) * 993239608359 * 119916729321472857526340271437144382652386289545146712678602633112773418284130293597766592632038090413563416155717180644795 := rfl
  have hBridge22 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0) = N3.frac (-12792760109881082732945627009278957966307004861238681764888181617188374692031066270663989581907716121619327641540302199344034139173668) (119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12792760109881082732945627009278957966307004861238681764888181617188374692031066270663989581907716121619327641540302199344034139173668 : Int) * (119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405 : Int) = (-25585520219762165465891254018557915932614009722477363529776363234376749384062132541327979163815432243238655283080604398688068278347336 : Int) * 1 * 119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0)) = N3.frac (-25585520219762165465891254018557915932614009722477363529776363234376749384062132541327979163815432243238655283080604398688068278347336) (119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (915592844668197774169075685401136812260739474437740051234651091457176440664626040113857506127374467805702811123591678096379404774823955714626549268346335879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106272019417 : Int) * (2075043470287936262405290776115539565790255829196077402096287253433630973502348207343349475587138598078018196399969537868050778432161 : Int) * (915592844668197774169075685401136812260739474437740051234651091457176440664626040113857506127374467805702811123591678096379404774823955714626549268346335879 : Int) = (220519059965558625059193468482881620571093816429722973175811555500508430736854161185887577455413160570417308648696882226522009109484578609270137 : Int) * 993239608359 * 921824740941324494754885159376500660095077216718896021344093861181024050040338711652924647205545713053070171299028065542094581114622647121093281 := rfl
  have hBridge32 : ((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) = N3.frac (220519059965558625059193468482881620571093816429722973175811555500508430736854161185887577455413160570417308648696882226522009109484578609270137) (915592844668197774169075685401136812260739474437740051234651091457176440664626040113857506127374467805702811123591678096379404774823955714626549268346335879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (993239608359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-106272019417 : Int) * (-106272019417 : Int) * (986524919613139702672881 : Int) = (11293742110967225019889 : Int) * 993239608359 * 993239608359 := rfl
  have hBridge37 : (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) = N3.frac (11293742110967225019889) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G010082P02LogY ^ 2) = (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogY) := pow_two q11EdgeS004G010082P02LogY
  have hBridge39 : (q11EdgeS004G010082P02LogY ^ 2) = N3.frac (11293742110967225019889) (986524919613139702672881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 986524919613139702672881 - (11293742110967225019889 : Int) * 1) * (986524919613139702672881 : Int) = (975231177502172477652992 : Int) * 1 * 986524919613139702672881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2)) = N3.frac (975231177502172477652992) (986524919613139702672881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (915592844668197774169075685401136812260739474437740051234651091457176440664626040113857506127374467805702811123591678096379404774823955714626549268346335879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (986524919613139702672881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (905111133298570683082226136596688857238168927594569205391943978079708879888751338004969779735635297101626866503992560145380691419457233308647127103808995328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (975231177502172477652992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (220519059965558625059193468482881620571093816429722973175811555500508430736854161185887577455413160570417308648696882226522009109484578609270137 : Int) * 986524919613139702672881 * (905111133298570683082226136596688857238168927594569205391943978079708879888751338004969779735635297101626866503992560145380691419457233308647127103808995328 : Int) = (220519059965558625059193468482881620571093816429722973175811555500508430736854161185887577455413160570417308648696882226522009109484578609270137 : Int) * 915592844668197774169075685401136812260739474437740051234651091457176440664626040113857506127374467805702811123591678096379404774823955714626549268346335879 * (975231177502172477652992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2))) = N3.frac (220519059965558625059193468482881620571093816429722973175811555500508430736854161185887577455413160570417308648696882226522009109484578609270137) (905111133298570683082226136596688857238168927594569205391943978079708879888751338004969779735635297101626866503992560145380691419457233308647127103808995328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (905111133298570683082226136596688857238168927594569205391943978079708879888751338004969779735635297101626866503992560145380691419457233308647127103808995328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (452555566649285341541113068298344428619084463797284602695971989039854439944375669002484889867817648550813433251996280072690345709728616654323563551904497664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (220519059965558625059193468482881620571093816429722973175811555500508430736854161185887577455413160570417308648696882226522009109484578609270137 : Int) * (452555566649285341541113068298344428619084463797284602695971989039854439944375669002484889867817648550813433251996280072690345709728616654323563551904497664 : Int) = (220519059965558625059193468482881620571093816429722973175811555500508430736854161185887577455413160570417308648696882226522009109484578609270137 : Int) * 1 * 905111133298570683082226136596688857238168927594569205391943978079708879888751338004969779735635297101626866503992560145380691419457233308647127103808995328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2)))) = N3.frac (220519059965558625059193468482881620571093816429722973175811555500508430736854161185887577455413160570417308648696882226522009109484578609270137) (452555566649285341541113068298344428619084463797284602695971989039854439944375669002484889867817648550813433251996280072690345709728616654323563551904497664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G010082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G010082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G010082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G010082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((886967588943 : Int) * 549755813888 - (443483794471 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G010082P02LogUp - q11EdgeS004G010082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (886967588942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (443483794471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (886967588942 : Int) = (1 : Int) * 1099511627776 * (443483794471 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G010082P02LogUp - q11EdgeS004G010082P02LogDown) / q11EdgeS004G010082P02LogDown) = N3.frac (1) (886967588942) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (452555566649285341541113068298344428619084463797284602695971989039854439944375669002484889867817648550813433251996280072690345709728616654323563551904497664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25585520219762165465891254018557915932614009722477363529776363234376749384062132541327979163815432243238655283080604398688068278347336 : Int) * 452555566649285341541113068298344428619084463797284602695971989039854439944375669002484889867817648550813433251996280072690345709728616654323563551904497664 - (220519059965558625059193468482881620571093816429722973175811555500508430736854161185887577455413160570417308648696882226522009109484578609270137 : Int) * 119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405) * (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 : Int) = (-37427695516471348890339598089784222774369271040318504487688500725749630914988749740764889877463080741113046418070042819781590362314244364435248962793352446713 : Int) * 119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405 * 452555566649285341541113068298344428619084463797284602695971989039854439944375669002484889867817648550813433251996280072690345709728616654323563551904497664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2))))) = N3.frac (-37427695516471348890339598089784222774369271040318504487688500725749630914988749740764889877463080741113046418070042819781590362314244364435248962793352446713) (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G010082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37427695516471348890339598089784222774369271040318504487688500725749630914988749740764889877463080741113046418070042819781590362314244364435248962793352446713 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640) * (16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000 : Int) = (19465615090100028499694099833446630062269745685683912829508763363374593603527701001162537523777456975784955304144348937322233558865379735625456740535572719691756205860030551 : Int) * 174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2))))) + ((q11EdgeS004G010082P02LogK : Rat) * L2.lo)) = N3.frac (19465615090100028499694099833446630062269745685683912829508763363374593603527701001162537523777456975784955304144348937322233558865379735625456740535572719691756205860030551) (16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (452555566649285341541113068298344428619084463797284602695971989039854439944375669002484889867817648550813433251996280072690345709728616654323563551904497664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25585520219762165465891254018557915932614009722477363529776363234376749384062132541327979163815432243238655283080604398688068278347336 : Int) * 452555566649285341541113068298344428619084463797284602695971989039854439944375669002484889867817648550813433251996280072690345709728616654323563551904497664 + (220519059965558625059193468482881620571093816429722973175811555500508430736854161185887577455413160570417308648696882226522009109484578609270137 : Int) * 119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405) * (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 : Int) = (-37427695516301549214166117948488643803637452192478762249037614036404256017253358249097512173349947306472378284430821492122093762999822417420945837264214441223 : Int) * 119106045266951912818510816728799040710992991864602697150091579152317235056835262597973375542939407918337959804114665862403840891841405 * 452555566649285341541113068298344428619084463797284602695971989039854439944375669002484889867817648550813433251996280072690345709728616654323563551904497664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2))))) = N3.frac (-37427695516301549214166117948488643803637452192478762249037614036404256017253358249097512173349947306472378284430821492122093762999822417420945837264214441223) (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (886967588942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37427695516301549214166117948488643803637452192478762249037614036404256017253358249097512173349947306472378284430821492122093762999822417420945837264214441223 : Int) * 886967588942 + (1 : Int) * 174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640) * (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 : Int) = (-37427695516105111491601975591307147301388834625294165453744047580995730294681506245057991346168686131239488300154777341325024301452433438512051255109837143303 : Int) * 174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 * 886967588942 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2))))) + ((q11EdgeS004G010082P02LogUp - q11EdgeS004G010082P02LogDown) / q11EdgeS004G010082P02LogDown)) = N3.frac (-37427695516105111491601975591307147301388834625294165453744047580995730294681506245057991346168686131239488300154777341325024301452433438512051255109837143303) (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G010082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37427695516105111491601975591307147301388834625294165453744047580995730294681506245057991346168686131239488300154777341325024301452433438512051255109837143303 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640) * (16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000 : Int) = (19465615090134955619815682845531307299395818900940991405022712584211024130679108426782386390245082009640915337858022058568637482325944164105525831748799642512212629041084329 : Int) * 174233893159974856493328531294862605018347518561954572037949215780343959378584632565956682599109794692063171802018567827985783098245517411914571967483231600640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2))))) + ((q11EdgeS004G010082P02LogUp - q11EdgeS004G010082P02LogDown) / q11EdgeS004G010082P02LogDown)) + ((q11EdgeS004G010082P02LogK : Rat) * L2.hi)) = N3.frac (19465615090134955619815682845531307299395818900940991405022712584211024130679108426782386390245082009640915337858022058568637482325944164105525831748799642512212629041084329) (16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1288057439959 : Int) * 16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000 ≤ (19465615090100028499694099833446630062269745685683912829508763363374593603527701001162537523777456975784955304144348937322233558865379735625456740535572719691756205860030551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3010341412391046731191067920103895153189653590046694821147066465794559745659079292136568323195010977480159782040578967819077384751667324854324649004058873311941147100184576 rfl
  have hInt115 : (19465615090100028499694099833446630062269745685683912829508763363374593603527701001162537523777456975784955304144348937322233558865379735625456740535572719691756205860030551 : Int) * 1099511627776 < ((1288057439959 : Int)+1) * 16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13605897483022815162780235189528845346149213460310606131568732463452720315927742508663438791130492819294053227032541895903321668654620575299271463007205126688058852899815423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2))))) + ((q11EdgeS004G010082P02LogK : Rat) * L2.lo))) = N3.frac (1288057439959) 1099511627776 := root129_rdn_cert (1288057439959 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1288057439962 : Int)-1) * 16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000 < (19465615090134955619815682845531307299395818900940991405022712584211024130679108426782386390245082009640915337858022058568637482325944164105525831748799642512212629041084329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8180638319972943590381009840901515192776422359009736511786093757081742575139108635463418274317729971652305613506525110892388979782991577347285036969093716387080558874722303 rfl
  have hInt119 : (19465615090134955619815682845531307299395818900940991405022712584211024130679108426782386390245082009640915337858022058568637482325944164105525831748799642512212629041084329 : Int) * 1099511627776 ≤ (1288057439962 : Int) * 16616238895413861893971303109632740499338867050357300952715798929247280061586821800800007114325503796774213009073120863722399053406287900153596112011264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8435600575440918303590293268731225306562444691347564440929705172165537486447713165336588840007773825121907395566595752830010073623296322806311075042170283612919441125277696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2))))) + ((q11EdgeS004G010082P02LogUp - q11EdgeS004G010082P02LogDown) / q11EdgeS004G010082P02LogDown)) + ((q11EdgeS004G010082P02LogK : Rat) * L2.hi))) = N3.frac (1288057439962) 1099511627776 := root129_rup_cert (1288057439962 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G010082P02LogPositive.lo = N3.frac (1288057439959) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G010082P02LogPositive.hi = N3.frac (644028719981) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1288057439959 : Int) * 1099511627776 = (1288057439959 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2))))) + ((q11EdgeS004G010082P02LogK : Rat) * L2.lo))) = q11EdgeS004G010082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1288057439962 : Int) * 549755813888 = (644028719981 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G010082P02LogY * q11EdgeS004G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G010082P02LogY) * q11EdgeS004G010082P02LogP6) / ((1 : Rat) - (q11EdgeS004G010082P02LogY ^ 2))))) + ((q11EdgeS004G010082P02LogUp - q11EdgeS004G010082P02LogDown) / q11EdgeS004G010082P02LogDown)) + ((q11EdgeS004G010082P02LogK : Rat) * L2.hi))) = q11EdgeS004G010082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G010082P02LogValue : QI := ⟨((1288057439959 : Rat) / 1099511627776), ((644028719981 : Rat) / 549755813888)⟩
theorem q11EdgeS004G010082P02LogValue_exact : logI q11EdgeS004G010082P02LogArgument = q11EdgeS004G010082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082P02LogArgument q11EdgeS004G010082P02LogK q11EdgeS004G010082P02LogPositive q11EdgeS004G010082P02LogValue q11EdgeS004G010082P02LogK_exact q11EdgeS004G010082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P02LogArgument = N3.frac (23939551308552072092320258337167995976441) (7419046466755587434695464801186025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7419046466755587434695464801186025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7419046466755587434695464801186024999999 rfl
  have hInt7 : (0 : Int) * 7419046466755587434695464801186025000000 < (23939551308552072092320258337167995976441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23939551308552072092320258337167995976440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P02LogPositive.lo = N3.frac (1288057439959) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G010082P02LogPositive.hi = N3.frac (644028719981) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G010082P02LogValue.lo = N3.frac (1288057439959) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G010082P02LogValue.hi = N3.frac (644028719981) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1288057439959 : Int) * 1099511627776 = (1288057439959 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G010082P02LogPositive.lo = q11EdgeS004G010082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (644028719981 : Int) * 549755813888 = (644028719981 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G010082P02LogPositive.hi = q11EdgeS004G010082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082P02AtanMagnitude : Rat := ((143730121759308978229 : Rat) / 57281789493750000000)
def q11EdgeS004G010082P02AtanReduced : Rat := ((57281789493750000000 : Rat) / 143730121759308978229)
def q11EdgeS004G010082P02AtanRatio : Rat := ((-29166542771808978229 : Rat) / 344742033012367956458)
def q11EdgeS004G010082P02AtanDown : Rat := ((-93023042881 : Rat) / 1099511627776)
def q11EdgeS004G010082P02AtanUp : Rat := ((-1453485045 : Rat) / 17179869184)
def q11EdgeS004G010082P02AtanIndex : Nat := 2
theorem q11EdgeS004G010082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082P02AtanArgument = q11EdgeS004G010082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082P02AtanArgument = N3.frac (143730121759308978229) (57281789493750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (0 : Int) * 57281789493750000000 ≤ (143730121759308978229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143730121759308978229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082P02AtanMagnitude = N3.frac (143730121759308978229) (57281789493750000000) := rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143730121759308978229 : Int) * 57281789493750000000 = (143730121759308978229 : Int) * 57281789493750000000 := rfl
  have hBridge11 : q11EdgeS004G010082P02AtanArgument = q11EdgeS004G010082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082P02AtanMagnitude = q11EdgeS004G010082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G010082P02AtanMagnitude = N3.frac (143730121759308978229) (57281789493750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt5 : (1 : Int) * 57281789493750000000 < (143730121759308978229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86448332265558978228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57281789493750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143730121759308978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (143730121759308978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57281789493750000000 * (143730121759308978229 : Int) = (57281789493750000000 : Int) * 1 * (143730121759308978229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082P02AtanMagnitude) = N3.frac (57281789493750000000) (143730121759308978229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082P02AtanReduced = N3.frac (57281789493750000000) (143730121759308978229) := rfl
  have hInt14 : (143730121759308978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (143730121759308978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57281789493750000000 : Int) * 143730121759308978229 = (57281789493750000000 : Int) * 143730121759308978229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082P02AtanMagnitude) = q11EdgeS004G010082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082P02AtanIndex_exact : atIdx q11EdgeS004G010082P02AtanReduced = q11EdgeS004G010082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G010082P02AtanReduced = N3.frac (57281789493750000000) (143730121759308978229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (143730121759308978229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143730121759308978228 rfl
  have hInt12 : (1 : Int) * 143730121759308978229 ≤ (57281789493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314524194190691021771 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (143730121759308978229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143730121759308978228 rfl
  have hInt24 : (3 : Int) * 143730121759308978229 ≤ (57281789493750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27063950672073065313 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (143730121759308978229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143730121759308978228 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (57281789493750000000 : Int) * 8 < (5 : Int) * 143730121759308978229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260396292846544891144 rfl
  have hBridge37 : q11EdgeS004G010082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G010082P02AtanIndex]
theorem q11EdgeS004G010082P02AtanRatio_exact : (q11EdgeS004G010082P02AtanReduced - (q11EdgeS004G010082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082P02AtanReduced * ((q11EdgeS004G010082P02AtanIndex : Rat) / 4)) = q11EdgeS004G010082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G010082P02AtanReduced = N3.frac (57281789493750000000) (143730121759308978229) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G010082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G010082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G010082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (143730121759308978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (287460243518617956458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57281789493750000000 : Int) * 2 - (1 : Int) * 143730121759308978229) * (287460243518617956458 : Int) = (-29166542771808978229 : Int) * 143730121759308978229 * 2 := rfl
  have hBridge16 : (q11EdgeS004G010082P02AtanReduced - ((q11EdgeS004G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-29166542771808978229) (287460243518617956458) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (143730121759308978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (143730121759308978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57281789493750000000 : Int) * (1 : Int) * (143730121759308978229 : Int) = (28640894746875000000 : Int) * 143730121759308978229 * 2 := rfl
  have hBridge22 : (q11EdgeS004G010082P02AtanReduced * ((q11EdgeS004G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (28640894746875000000) (143730121759308978229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (143730121759308978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (143730121759308978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 143730121759308978229 + (28640894746875000000 : Int) * 1) * (143730121759308978229 : Int) = (172371016506183978229 : Int) * 1 * 143730121759308978229 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082P02AtanReduced * ((q11EdgeS004G010082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (172371016506183978229) (143730121759308978229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (287460243518617956458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (143730121759308978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344742033012367956458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172371016506183978229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-29166542771808978229 : Int) * 143730121759308978229 * (344742033012367956458 : Int) = (-29166542771808978229 : Int) * 287460243518617956458 * (172371016506183978229 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P02AtanReduced - ((q11EdgeS004G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P02AtanReduced * ((q11EdgeS004G010082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-29166542771808978229) (344742033012367956458) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082P02AtanRatio = N3.frac (-29166542771808978229) (344742033012367956458) := rfl
  have hInt35 : (344742033012367956458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (344742033012367956458 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-29166542771808978229 : Int) * 344742033012367956458 = (-29166542771808978229 : Int) * 344742033012367956458 := rfl
  have hBridge38 : ((q11EdgeS004G010082P02AtanReduced - ((q11EdgeS004G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P02AtanReduced * ((q11EdgeS004G010082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082P02AtanDown_exact : rdn q11EdgeS004G010082P02AtanRatio = q11EdgeS004G010082P02AtanDown := by
  have hBridge1 : q11EdgeS004G010082P02AtanRatio = N3.frac (-29166542771808978229) (344742033012367956458) := rfl
  have hInt2 : 0 < (344742033012367956458 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-93023042881 : Int) * 344742033012367956458 ≤ (-29166542771808978229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162605440243739186794 rfl
  have hInt4 : (-29166542771808978229 : Int) * 1099511627776 < ((-93023042881 : Int)+1) * 344742033012367956458 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182136592768628769663 rfl
  have hBridge5 : (rdn q11EdgeS004G010082P02AtanRatio) = N3.frac (-93023042881) 1099511627776 := root129_rdn_cert (-93023042881 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93023042881 : Int) * 1099511627776 = (-93023042881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082P02AtanRatio) = q11EdgeS004G010082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082P02AtanUp_exact : rup q11EdgeS004G010082P02AtanRatio = q11EdgeS004G010082P02AtanUp := by
  have hBridge1 : q11EdgeS004G010082P02AtanRatio = N3.frac (-29166542771808978229) (344742033012367956458) := rfl
  have hInt2 : 0 < (344742033012367956458 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-93023042880 : Int)-1) * 344742033012367956458 < (-29166542771808978229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162605440243739186793 rfl
  have hInt4 : (-29166542771808978229 : Int) * 1099511627776 ≤ (-93023042880 : Int) * 344742033012367956458 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182136592768628769664 rfl
  have hBridge5 : (rup q11EdgeS004G010082P02AtanRatio) = N3.frac (-93023042880) 1099511627776 := root129_rup_cert (-93023042880 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P02AtanUp = N3.frac (-1453485045) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93023042880 : Int) * 17179869184 = (-1453485045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082P02AtanRatio) = q11EdgeS004G010082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082P02AtanH0 : Rat := ((8926238825073901078392132491869733741930895954269907289935062323272009959697948181640729526828444000316839856895301427750213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G010082P02AtanH1 : Rat := ((2456523597182835362012290311976674475191614524897359365741810014310997323060768216023864576029896507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G010082P02AtanH2 : Rat := ((1218199501135534365027963566496781361203275204609631221341197978418210765893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G010082P02AtanH3 : Rat := ((143887868521740215873329967730839678738713759443775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G010082P02AtanH4 : Rat := ((13220304437199357638746487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P02AtanP1 : Rat := ((8653286506840364780161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082P02AtanP2 : Rat := ((74879367369465522461275888578667045859185921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082P02AtanP3 : Rat := ((647952619298938705044434204828178187141158169082352107863591313281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082P02AtanP4 : Rat := ((5606919657651378036954013385849794327629187508746998799552491296142877759547336844618241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082P02AtanP5 : Rat := ((48518282218492667024961523059920959791215304919489328649280990682350074217961458001419537513056569513935516801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082P02AtanP6 : Rat := ((419842596856355394797383658156844235013626184805473194189507634748630128403873796854788627457427175857679263194964822508402286984961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082P02AtanH6_exact : hsum (-q11EdgeS004G010082P02AtanDown ^ 2) 6 0 = q11EdgeS004G010082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge8 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (-8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082P02AtanH5_exact : hsum (-q11EdgeS004G010082P02AtanDown ^ 2) 5 1 = q11EdgeS004G010082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge8 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (-8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8653286506840364780161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH6)) = q11EdgeS004G010082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P02AtanDown ^ 2) 5 0 q11EdgeS004G010082P02AtanH6 q11EdgeS004G010082P02AtanH5 q11EdgeS004G010082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f5d52e9debf1f6cf : q11EdgeS004G010082P02AtanH4 = N3.frac (13220304437199357638746487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanH4_exact : hsum (-q11EdgeS004G010082P02AtanDown ^ 2) 4 2 = q11EdgeS004G010082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge8 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (-8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P02AtanH4 = N3.frac (13220304437199357638746487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5d52e9debf1f6cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8653286506840364780161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8653286506840364780161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH5) = N3.frac (-8653286506840364780161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8653286506840364780161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220304437199357638746487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH5)) = N3.frac (13220304437199357638746487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220304437199357638746487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220304437199357638746487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH5)) = q11EdgeS004G010082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P02AtanDown ^ 2) 4 1 q11EdgeS004G010082P02AtanH5 q11EdgeS004G010082P02AtanH4 q11EdgeS004G010082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c6ee2ff5be44017b : q11EdgeS004G010082P02AtanH3 = N3.frac (143887868521740215873329967730839678738713759443775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanH3_exact : hsum (-q11EdgeS004G010082P02AtanDown ^ 2) 3 3 = q11EdgeS004G010082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge8 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (-8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P02AtanH3 = N3.frac (143887868521740215873329967730839678738713759443775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6ee2ff5be44017b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P02AtanH4 = N3.frac (13220304437199357638746487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5d52e9debf1f6cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8653286506840364780161 : Int) * (13220304437199357638746487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-114399082002739004119261529724620029603366044407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH4) = N3.frac (-114399082002739004119261529724620029603366044407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-114399082002739004119261529724620029603366044407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143887868521740215873329967730839678738713759443775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH4)) = N3.frac (143887868521740215873329967730839678738713759443775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143887868521740215873329967730839678738713759443775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143887868521740215873329967730839678738713759443775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH4)) = q11EdgeS004G010082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P02AtanDown ^ 2) 3 2 q11EdgeS004G010082P02AtanH4 q11EdgeS004G010082P02AtanH3 q11EdgeS004G010082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_86239dfff2374734 : q11EdgeS004G010082P02AtanH2 = N3.frac (1218199501135534365027963566496781361203275204609631221341197978418210765893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanH2_exact : hsum (-q11EdgeS004G010082P02AtanDown ^ 2) 2 4 = q11EdgeS004G010082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge8 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (-8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P02AtanH2 = N3.frac (1218199501135534365027963566496781361203275204609631221341197978418210765893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86239dfff2374734
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P02AtanH3 = N3.frac (143887868521740215873329967730839678738713759443775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6ee2ff5be44017b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8653286506840364780161 : Int) * (143887868521740215873329967730839678738713759443775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1245102951177195074652320303612234053034227185034543327415023815514947775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH3) = N3.frac (-1245102951177195074652320303612234053034227185034543327415023815514947775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1245102951177195074652320303612234053034227185034543327415023815514947775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218199501135534365027963566496781361203275204609631221341197978418210765893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH3)) = N3.frac (1218199501135534365027963566496781361203275204609631221341197978418210765893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218199501135534365027963566496781361203275204609631221341197978418210765893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218199501135534365027963566496781361203275204609631221341197978418210765893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH3)) = q11EdgeS004G010082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P02AtanDown ^ 2) 2 3 q11EdgeS004G010082P02AtanH3 q11EdgeS004G010082P02AtanH2 q11EdgeS004G010082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_86bb65c2bb957e29 : q11EdgeS004G010082P02AtanH1 = N3.frac (2456523597182835362012290311976674475191614524897359365741810014310997323060768216023864576029896507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanH1_exact : hsum (-q11EdgeS004G010082P02AtanDown ^ 2) 1 5 = q11EdgeS004G010082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge8 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (-8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P02AtanH1 = N3.frac (2456523597182835362012290311976674475191614524897359365741810014310997323060768216023864576029896507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86bb65c2bb957e29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P02AtanH2 = N3.frac (1218199501135534365027963566496781361203275204609631221341197978418210765893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86239dfff2374734
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8653286506840364780161 : Int) * (1218199501135534365027963566496781361203275204609631221341197978418210765893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10541429305815783153959758649158217174509198424574583547023042723666460215871619252656634381848773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH2) = N3.frac (-10541429305815783153959758649158217174509198424574583547023042723666460215871619252656634381848773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10541429305815783153959758649158217174509198424574583547023042723666460215871619252656634381848773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456523597182835362012290311976674475191614524897359365741810014310997323060768216023864576029896507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH2)) = N3.frac (2456523597182835362012290311976674475191614524897359365741810014310997323060768216023864576029896507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456523597182835362012290311976674475191614524897359365741810014310997323060768216023864576029896507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456523597182835362012290311976674475191614524897359365741810014310997323060768216023864576029896507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH2)) = q11EdgeS004G010082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P02AtanDown ^ 2) 1 4 q11EdgeS004G010082P02AtanH2 q11EdgeS004G010082P02AtanH1 q11EdgeS004G010082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2e2f5f8300efa7d1 : q11EdgeS004G010082P02AtanH0 = N3.frac (8926238825073901078392132491869733741930895954269907289935062323272009959697948181640729526828444000316839856895301427750213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanH0_exact : hsum (-q11EdgeS004G010082P02AtanDown ^ 2) 0 6 = q11EdgeS004G010082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge8 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (-8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P02AtanH0 = N3.frac (8926238825073901078392132491869733741930895954269907289935062323272009959697948181640729526828444000316839856895301427750213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e2f5f8300efa7d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P02AtanH1 = N3.frac (2456523597182835362012290311976674475191614524897359365741810014310997323060768216023864576029896507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_86bb65c2bb957e29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8653286506840364780161 : Int) * (2456523597182835362012290311976674475191614524897359365741810014310997323060768216023864576029896507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21257002497237184765627439120702402621534617883352182023172347141334050590406557750991622287233585608564633990268636797627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH1) = N3.frac (-21257002497237184765627439120702402621534617883352182023172347141334050590406557750991622287233585608564633990268636797627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21257002497237184765627439120702402621534617883352182023172347141334050590406557750991622287233585608564633990268636797627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926238825073901078392132491869733741930895954269907289935062323272009959697948181640729526828444000316839856895301427750213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH1)) = N3.frac (8926238825073901078392132491869733741930895954269907289935062323272009959697948181640729526828444000316839856895301427750213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926238825073901078392132491869733741930895954269907289935062323272009959697948181640729526828444000316839856895301427750213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926238825073901078392132491869733741930895954269907289935062323272009959697948181640729526828444000316839856895301427750213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P02AtanDown ^ 2)) * q11EdgeS004G010082P02AtanH1)) = q11EdgeS004G010082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P02AtanDown ^ 2) 0 5 q11EdgeS004G010082P02AtanH1 q11EdgeS004G010082P02AtanH0 q11EdgeS004G010082P02AtanH1_exact hBridge33
theorem q11EdgeS004G010082P02AtanP0_exact : (q11EdgeS004G010082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G010082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_feac3cc575f81b7f : q11EdgeS004G010082P02AtanP1 = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanP1_exact : (q11EdgeS004G010082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G010082P02AtanP1 = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_feac3cc575f81b7f
  have hBridge2 : q11EdgeS004G010082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge10 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8653286506840364780161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P02AtanP0 * (q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8653286506840364780161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8653286506840364780161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P02AtanP0 * (q11EdgeS004G010082P02AtanDown ^ 2)) = q11EdgeS004G010082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02AtanDown ^ 2) 0 q11EdgeS004G010082P02AtanP0 q11EdgeS004G010082P02AtanP1 q11EdgeS004G010082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4c268b586d5663aa : q11EdgeS004G010082P02AtanP2 = N3.frac (74879367369465522461275888578667045859185921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanP2_exact : (q11EdgeS004G010082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G010082P02AtanP2 = N3.frac (74879367369465522461275888578667045859185921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c268b586d5663aa
  have hBridge2 : q11EdgeS004G010082P02AtanP1 = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_feac3cc575f81b7f
  have hBridge3 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge10 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8653286506840364780161 : Int) * (8653286506840364780161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (74879367369465522461275888578667045859185921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P02AtanP1 * (q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (74879367369465522461275888578667045859185921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74879367369465522461275888578667045859185921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (74879367369465522461275888578667045859185921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P02AtanP1 * (q11EdgeS004G010082P02AtanDown ^ 2)) = q11EdgeS004G010082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02AtanDown ^ 2) 1 q11EdgeS004G010082P02AtanP1 q11EdgeS004G010082P02AtanP2 q11EdgeS004G010082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aa93e659089a0659 : q11EdgeS004G010082P02AtanP3 = N3.frac (647952619298938705044434204828178187141158169082352107863591313281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanP3_exact : (q11EdgeS004G010082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G010082P02AtanP3 = N3.frac (647952619298938705044434204828178187141158169082352107863591313281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa93e659089a0659
  have hBridge2 : q11EdgeS004G010082P02AtanP2 = N3.frac (74879367369465522461275888578667045859185921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c268b586d5663aa
  have hBridge3 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge10 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74879367369465522461275888578667045859185921 : Int) * (8653286506840364780161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (647952619298938705044434204828178187141158169082352107863591313281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P02AtanP2 * (q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (647952619298938705044434204828178187141158169082352107863591313281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (647952619298938705044434204828178187141158169082352107863591313281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (647952619298938705044434204828178187141158169082352107863591313281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P02AtanP2 * (q11EdgeS004G010082P02AtanDown ^ 2)) = q11EdgeS004G010082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02AtanDown ^ 2) 2 q11EdgeS004G010082P02AtanP2 q11EdgeS004G010082P02AtanP3 q11EdgeS004G010082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ab71086d8bf29aed : q11EdgeS004G010082P02AtanP4 = N3.frac (5606919657651378036954013385849794327629187508746998799552491296142877759547336844618241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanP4_exact : (q11EdgeS004G010082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G010082P02AtanP4 = N3.frac (5606919657651378036954013385849794327629187508746998799552491296142877759547336844618241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab71086d8bf29aed
  have hBridge2 : q11EdgeS004G010082P02AtanP3 = N3.frac (647952619298938705044434204828178187141158169082352107863591313281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa93e659089a0659
  have hBridge3 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge10 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (647952619298938705044434204828178187141158169082352107863591313281 : Int) * (8653286506840364780161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5606919657651378036954013385849794327629187508746998799552491296142877759547336844618241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P02AtanP3 * (q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (5606919657651378036954013385849794327629187508746998799552491296142877759547336844618241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5606919657651378036954013385849794327629187508746998799552491296142877759547336844618241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5606919657651378036954013385849794327629187508746998799552491296142877759547336844618241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P02AtanP3 * (q11EdgeS004G010082P02AtanDown ^ 2)) = q11EdgeS004G010082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02AtanDown ^ 2) 3 q11EdgeS004G010082P02AtanP3 q11EdgeS004G010082P02AtanP4 q11EdgeS004G010082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_73bd237fd1ce925f : q11EdgeS004G010082P02AtanP5 = N3.frac (48518282218492667024961523059920959791215304919489328649280990682350074217961458001419537513056569513935516801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanP5_exact : (q11EdgeS004G010082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G010082P02AtanP5 = N3.frac (48518282218492667024961523059920959791215304919489328649280990682350074217961458001419537513056569513935516801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73bd237fd1ce925f
  have hBridge2 : q11EdgeS004G010082P02AtanP4 = N3.frac (5606919657651378036954013385849794327629187508746998799552491296142877759547336844618241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab71086d8bf29aed
  have hBridge3 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge10 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5606919657651378036954013385849794327629187508746998799552491296142877759547336844618241 : Int) * (8653286506840364780161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48518282218492667024961523059920959791215304919489328649280990682350074217961458001419537513056569513935516801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P02AtanP4 * (q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (48518282218492667024961523059920959791215304919489328649280990682350074217961458001419537513056569513935516801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48518282218492667024961523059920959791215304919489328649280990682350074217961458001419537513056569513935516801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48518282218492667024961523059920959791215304919489328649280990682350074217961458001419537513056569513935516801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P02AtanP4 * (q11EdgeS004G010082P02AtanDown ^ 2)) = q11EdgeS004G010082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02AtanDown ^ 2) 4 q11EdgeS004G010082P02AtanP4 q11EdgeS004G010082P02AtanP5 q11EdgeS004G010082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bbecd117806fdfb0 : q11EdgeS004G010082P02AtanP6 = N3.frac (419842596856355394797383658156844235013626184805473194189507634748630128403873796854788627457427175857679263194964822508402286984961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanP6_exact : (q11EdgeS004G010082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G010082P02AtanP6 = N3.frac (419842596856355394797383658156844235013626184805473194189507634748630128403873796854788627457427175857679263194964822508402286984961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bbecd117806fdfb0
  have hBridge2 : q11EdgeS004G010082P02AtanP5 = N3.frac (48518282218492667024961523059920959791215304919489328649280990682350074217961458001419537513056569513935516801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_73bd237fd1ce925f
  have hBridge3 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93023042881 : Int) * (-93023042881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8653286506840364780161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P02AtanDown ^ 2) = (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanDown) := pow_two q11EdgeS004G010082P02AtanDown
  have hBridge10 : (q11EdgeS004G010082P02AtanDown ^ 2) = N3.frac (8653286506840364780161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48518282218492667024961523059920959791215304919489328649280990682350074217961458001419537513056569513935516801 : Int) * (8653286506840364780161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (419842596856355394797383658156844235013626184805473194189507634748630128403873796854788627457427175857679263194964822508402286984961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P02AtanP5 * (q11EdgeS004G010082P02AtanDown ^ 2)) = N3.frac (419842596856355394797383658156844235013626184805473194189507634748630128403873796854788627457427175857679263194964822508402286984961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419842596856355394797383658156844235013626184805473194189507634748630128403873796854788627457427175857679263194964822508402286984961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (419842596856355394797383658156844235013626184805473194189507634748630128403873796854788627457427175857679263194964822508402286984961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P02AtanP5 * (q11EdgeS004G010082P02AtanDown ^ 2)) = q11EdgeS004G010082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P02AtanDown ^ 2) 5 q11EdgeS004G010082P02AtanP5 q11EdgeS004G010082P02AtanP6 q11EdgeS004G010082P02AtanP5_exact hBridge19
def q11EdgeS004G010082P02AtanSeries : QI := ⟨((-13049745723083868239908185037933253128975760295447390003066566535429896058887784822396713954703829990952128515374778364231350012970588005418113516643777930333129 : Rat) / (45045 * 2 ^ 520)), ((-13049745722942978425060479038604913925718655543131732040112078254671790288442839786388370294273651849011657927295364476790436676836872475730359722399691658753079 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G010082P02AtanShifted : QI := ⟨((5591957694650642513209893146600087770190874669963549367150736321096226719987853813599693266934672454298766607160900076474987518352489138206688149771380476328880058374056163463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1118391538932815762602197409925879806475056659553145524097155456993170807989270588755778688954756982512707440877717801734042255644737752211667198325453957236492844761820407781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G010082P02AtanPositive : QI := ⟨((3513883056759283623392396315647199884910829903233239787480401008341352622847669741765942500585220487784627924321852817148003587447208666869753556070269031592204139184608794651 : Rat) / (859165191650390625 * 2 ^ 520)), ((17569415283809854416836800421231651542005930208915176792642845326058395360917985268846857854194739179850268669491363194314672542450505928899720717867789171579648453120721569657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G010082P02AtanValue : QI := ⟨((1310124932389 : Rat) / 1099511627776), ((1310124932391 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_114aa4b651ac0caf : q11EdgeS004G010082P02AtanSeries.lo = N3.frac (-13049745723083868239908185037933253128975760295447390003066566535429896058887784822396713954703829990952128515374778364231350012970588005418113516643777930333129) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13f4755c2253f896 : q11EdgeS004G010082P02AtanSeries.hi = N3.frac (-13049745722942978425060479038604913925718655543131732040112078254671790288442839786388370294273651849011657927295364476790436676836872475730359722399691658753079) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanSeries_exact : atser q11EdgeS004G010082P02AtanRatio = q11EdgeS004G010082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082P02AtanRatio q11EdgeS004G010082P02AtanDown q11EdgeS004G010082P02AtanUp q11EdgeS004G010082P02AtanH0 q11EdgeS004G010082P02AtanP6 q11EdgeS004G010082P02AtanSeries
    q11EdgeS004G010082P02AtanDown_exact q11EdgeS004G010082P02AtanUp_exact q11EdgeS004G010082P02AtanH0_exact q11EdgeS004G010082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P02AtanDown = N3.frac (-93023042881) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P02AtanUp = N3.frac (-1453485045) (17179869184) := rfl
  have hBridge6 : q11EdgeS004G010082P02AtanH0 = N3.frac (8926238825073901078392132491869733741930895954269907289935062323272009959697948181640729526828444000316839856895301427750213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e2f5f8300efa7d1
  have hBridge7 : q11EdgeS004G010082P02AtanP6 = N3.frac (419842596856355394797383658156844235013626184805473194189507634748630128403873796854788627457427175857679263194964822508402286984961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bbecd117806fdfb0
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-93023042881 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93023042880 rfl
  have hBridge11 : q11EdgeS004G010082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-93023042881 : Int) * (8926238825073901078392132491869733741930895954269907289935062323272009959697948181640729526828444000316839856895301427750213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-830345896990896558009223483324231625741690322092799000879523802203139666708041315508481559710285186171980571594381528241028587255883653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanH0) = N3.frac (-830345896990896558009223483324231625741690322092799000879523802203139666708041315508481559710285186171980571594381528241028587255883653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G010082P02AtanDown) = N3.frac (93023042881) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-93023042881) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (93023042881 : Int) * (419842596856355394797383658156844235013626184805473194189507634748630128403873796854788627457427175857679263194964822508402286984961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (39055035890639143687612704339332766697310190208463963586586608747498706090522088291335285422163382181743626053329697747485659925000495305112641 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G010082P02AtanDown) * q11EdgeS004G010082P02AtanP6) = N3.frac (39055035890639143687612704339332766697310190208463963586586608747498706090522088291335285422163382181743626053329697747485659925000495305112641) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (39055035890639143687612704339332766697310190208463963586586608747498706090522088291335285422163382181743626053329697747485659925000495305112641 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (39055035890639143687612704339332766697310190208463963586586608747498706090522088291335285422163382181743626053329697747485659925000495305112641 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G010082P02AtanDown) * q11EdgeS004G010082P02AtanP6) / (13 : Rat)) = N3.frac (39055035890639143687612704339332766697310190208463963586586608747498706090522088291335285422163382181743626053329697747485659925000495305112641) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-830345896990896558009223483324231625741690322092799000879523802203139666708041315508481559710285186171980571594381528241028587255883653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (39055035890639143687612704339332766697310190208463963586586608747498706090522088291335285422163382181743626053329697747485659925000495305112641 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13049745723083868239908185037933253128975760295447390003066566535429896058887784822396713954703829990952128515374778364231350012970588005418113516643777930333129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanH0) - (((-q11EdgeS004G010082P02AtanDown) * q11EdgeS004G010082P02AtanP6) / (13 : Rat))) = N3.frac (-13049745723083868239908185037933253128975760295447390003066566535429896058887784822396713954703829990952128515374778364231350012970588005418113516643777930333129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-830345896990896558009223483324231625741690322092799000879523802203139666708041315508481559710285186171980571594381528241028587255883653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (39055035890639143687612704339332766697310190208463963586586608747498706090522088291335285422163382181743626053329697747485659925000495305112641 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13049745723083597588509462908667497972934688719374177643448421880162241013689164656363506636631971037424152923136258880902800438165197929794833263211313499730999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanH0) + (((-q11EdgeS004G010082P02AtanDown) * q11EdgeS004G010082P02AtanP6) / (13 : Rat))) = N3.frac (-13049745723083597588509462908667497972934688719374177643448421880162241013689164656363506636631971037424152923136258880902800438165197929794833263211313499730999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1453485045 : Int) * 1099511627776 - (-93023042881 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G010082P02AtanUp - q11EdgeS004G010082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13049745723083597588509462908667497972934688719374177643448421880162241013689164656363506636631971037424152923136258880902800438165197929794833263211313499730999 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13049745722942978425060479038604913925718655543131732040112078254671790288442839786388370294273651849011657927295364476790436676836872475730359722399691658753079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanH0) + (((-q11EdgeS004G010082P02AtanDown) * q11EdgeS004G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P02AtanUp - q11EdgeS004G010082P02AtanDown)) = N3.frac (-13049745722942978425060479038604913925718655543131732040112078254671790288442839786388370294273651849011657927295364476790436676836872475730359722399691658753079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G010082P02AtanSeries.lo = N3.frac (-13049745723083868239908185037933253128975760295447390003066566535429896058887784822396713954703829990952128515374778364231350012970588005418113516643777930333129) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_114aa4b651ac0caf
  have hBridge53 : q11EdgeS004G010082P02AtanSeries.hi = N3.frac (-13049745722942978425060479038604913925718655543131732040112078254671790288442839786388370294273651849011657927295364476790436676836872475730359722399691658753079) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13f4755c2253f896
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13049745723083868239908185037933253128975760295447390003066566535429896058887784822396713954703829990952128515374778364231350012970588005418113516643777930333129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13049745723083868239908185037933253128975760295447390003066566535429896058887784822396713954703829990952128515374778364231350012970588005418113516643777930333129 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanH0) - (((-q11EdgeS004G010082P02AtanDown) * q11EdgeS004G010082P02AtanP6) / (13 : Rat))) = q11EdgeS004G010082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13049745722942978425060479038604913925718655543131732040112078254671790288442839786388370294273651849011657927295364476790436676836872475730359722399691658753079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13049745722942978425060479038604913925718655543131732040112078254671790288442839786388370294273651849011657927295364476790436676836872475730359722399691658753079 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G010082P02AtanDown * q11EdgeS004G010082P02AtanH0) + (((-q11EdgeS004G010082P02AtanDown) * q11EdgeS004G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P02AtanUp - q11EdgeS004G010082P02AtanDown)) = q11EdgeS004G010082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a46a3d42933ab12e : q11EdgeS004G010082P02AtanShifted.lo = N3.frac (5591957694650642513209893146600087770190874669963549367150736321096226719987853813599693266934672454298766607160900076474987518352489138206688149771380476328880058374056163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f08a39c894ff836 : q11EdgeS004G010082P02AtanShifted.hi = N3.frac (1118391538932815762602197409925879806475056659553145524097155456993170807989270588755778688954756982512707440877717801734042255644737752211667198325453957236492844761820407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanShifted_exact : atanS q11EdgeS004G010082P02AtanReduced = q11EdgeS004G010082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082P02AtanReduced q11EdgeS004G010082P02AtanRatio q11EdgeS004G010082P02AtanIndex q11EdgeS004G010082P02AtanSeries q11EdgeS004G010082P02AtanShifted
    q11EdgeS004G010082P02AtanIndex_exact q11EdgeS004G010082P02AtanRatio_exact q11EdgeS004G010082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082P02AtanSeries.lo = N3.frac (-13049745723083868239908185037933253128975760295447390003066566535429896058887784822396713954703829990952128515374778364231350012970588005418113516643777930333129) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_114aa4b651ac0caf
  have hBridge9 : q11EdgeS004G010082P02AtanSeries.hi = N3.frac (-13049745722942978425060479038604913925718655543131732040112078254671790288442839786388370294273651849011657927295364476790436676836872475730359722399691658753079) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13f4755c2253f896
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13049745723083868239908185037933253128975760295447390003066566535429896058887784822396713954703829990952128515374778364231350012970588005418113516643777930333129 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5591957694650642513209893146600087770190874669963549367150736321096226719987853813599693266934672454298766607160900076474987518352489138206688149771380476328880058374056163463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G010082P02AtanSeries.lo) = N3.frac (5591957694650642513209893146600087770190874669963549367150736321096226719987853813599693266934672454298766607160900076474987518352489138206688149771380476328880058374056163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13049745722942978425060479038604913925718655543131732040112078254671790288442839786388370294273651849011657927295364476790436676836872475730359722399691658753079 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1118391538932815762602197409925879806475056659553145524097155456993170807989270588755778688954756982512707440877717801734042255644737752211667198325453957236492844761820407781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G010082P02AtanSeries.hi) = N3.frac (1118391538932815762602197409925879806475056659553145524097155456993170807989270588755778688954756982512707440877717801734042255644737752211667198325453957236492844761820407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082P02AtanShifted.lo = N3.frac (5591957694650642513209893146600087770190874669963549367150736321096226719987853813599693266934672454298766607160900076474987518352489138206688149771380476328880058374056163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a46a3d42933ab12e
  have hBridge21 : q11EdgeS004G010082P02AtanShifted.hi = N3.frac (1118391538932815762602197409925879806475056659553145524097155456993170807989270588755778688954756982512707440877717801734042255644737752211667198325453957236492844761820407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f08a39c894ff836
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5591957694650642513209893146600087770190874669963549367150736321096226719987853813599693266934672454298766607160900076474987518352489138206688149771380476328880058374056163463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5591957694650642513209893146600087770190874669963549367150736321096226719987853813599693266934672454298766607160900076474987518352489138206688149771380476328880058374056163463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G010082P02AtanSeries.lo) = q11EdgeS004G010082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1118391538932815762602197409925879806475056659553145524097155456993170807989270588755778688954756982512707440877717801734042255644737752211667198325453957236492844761820407781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1118391538932815762602197409925879806475056659553145524097155456993170807989270588755778688954756982512707440877717801734042255644737752211667198325453957236492844761820407781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G010082P02AtanSeries.hi) = q11EdgeS004G010082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7fd69c42c7ad30ad : q11EdgeS004G010082P02AtanPositive.lo = N3.frac (3513883056759283623392396315647199884910829903233239787480401008341352622847669741765942500585220487784627924321852817148003587447208666869753556070269031592204139184608794651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62f8bad98270252c : q11EdgeS004G010082P02AtanPositive.hi = N3.frac (17569415283809854416836800421231651542005930208915176792642845326058395360917985268846857854194739179850268669491363194314672542450505928899720717867789171579648453120721569657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P02AtanPositive_exact : atanP q11EdgeS004G010082P02AtanMagnitude = q11EdgeS004G010082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082P02AtanMagnitude q11EdgeS004G010082P02AtanReduced q11EdgeS004G010082P02AtanShifted q11EdgeS004G010082P02AtanPositive
    q11EdgeS004G010082P02AtanReduced_exact q11EdgeS004G010082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P02AtanMagnitude = N3.frac (143730121759308978229) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (1 : Int) * 57281789493750000000 < (143730121759308978229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86448332265558978228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082P02AtanShifted.lo = N3.frac (5591957694650642513209893146600087770190874669963549367150736321096226719987853813599693266934672454298766607160900076474987518352489138206688149771380476328880058374056163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a46a3d42933ab12e
  have hBridge24 : q11EdgeS004G010082P02AtanShifted.hi = N3.frac (1118391538932815762602197409925879806475056659553145524097155456993170807989270588755778688954756982512707440877717801734042255644737752211667198325453957236492844761820407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f08a39c894ff836
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1118391538932815762602197409925879806475056659553145524097155456993170807989270588755778688954756982512707440877717801734042255644737752211667198325453957236492844761820407781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3513883056759283623392396315647199884910829903233239787480401008341352622847669741765942500585220487784627924321852817148003587447208666869753556070269031592204139184608794651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P02AtanShifted.hi) = N3.frac (3513883056759283623392396315647199884910829903233239787480401008341352622847669741765942500585220487784627924321852817148003587447208666869753556070269031592204139184608794651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5591957694650642513209893146600087770190874669963549367150736321096226719987853813599693266934672454298766607160900076474987518352489138206688149771380476328880058374056163463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17569415283809854416836800421231651542005930208915176792642845326058395360917985268846857854194739179850268669491363194314672542450505928899720717867789171579648453120721569657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P02AtanShifted.lo) = N3.frac (17569415283809854416836800421231651542005930208915176792642845326058395360917985268846857854194739179850268669491363194314672542450505928899720717867789171579648453120721569657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082P02AtanPositive.lo = N3.frac (3513883056759283623392396315647199884910829903233239787480401008341352622847669741765942500585220487784627924321852817148003587447208666869753556070269031592204139184608794651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fd69c42c7ad30ad
  have hBridge46 : q11EdgeS004G010082P02AtanPositive.hi = N3.frac (17569415283809854416836800421231651542005930208915176792642845326058395360917985268846857854194739179850268669491363194314672542450505928899720717867789171579648453120721569657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62f8bad98270252c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3513883056759283623392396315647199884910829903233239787480401008341352622847669741765942500585220487784627924321852817148003587447208666869753556070269031592204139184608794651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3513883056759283623392396315647199884910829903233239787480401008341352622847669741765942500585220487784627924321852817148003587447208666869753556070269031592204139184608794651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P02AtanShifted.hi) = q11EdgeS004G010082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17569415283809854416836800421231651542005930208915176792642845326058395360917985268846857854194739179850268669491363194314672542450505928899720717867789171579648453120721569657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17569415283809854416836800421231651542005930208915176792642845326058395360917985268846857854194739179850268669491363194314672542450505928899720717867789171579648453120721569657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P02AtanShifted.lo) = q11EdgeS004G010082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082P02AtanValue_exact : atanI q11EdgeS004G010082P02AtanArgument = q11EdgeS004G010082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082P02AtanArgument q11EdgeS004G010082P02AtanMagnitude q11EdgeS004G010082P02AtanPositive q11EdgeS004G010082P02AtanValue
    q11EdgeS004G010082P02AtanMagnitude_exact q11EdgeS004G010082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P02AtanArgument = N3.frac (143730121759308978229) (57281789493750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57281789493750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57281789493749999999 rfl
  have hInt7 : (0 : Int) * 57281789493750000000 ≤ (143730121759308978229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143730121759308978229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P02AtanPositive.lo = N3.frac (3513883056759283623392396315647199884910829903233239787480401008341352622847669741765942500585220487784627924321852817148003587447208666869753556070269031592204139184608794651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fd69c42c7ad30ad
  have hBridge10 : q11EdgeS004G010082P02AtanPositive.hi = N3.frac (17569415283809854416836800421231651542005930208915176792642845326058395360917985268846857854194739179850268669491363194314672542450505928899720717867789171579648453120721569657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62f8bad98270252c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1310124932389 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3513883056759283623392396315647199884910829903233239787480401008341352622847669741765942500585220487784627924321852817148003587447208666869753556070269031592204139184608794651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 490658440062579953232031244048435775482143654901029434026313559073163079289408461598605780924930555883880142720354720071619200951279028561958387118975168954081172486331826176 rfl
  have hInt13 : (3513883056759283623392396315647199884910829903233239787480401008341352622847669741765942500585220487784627924321852817148003587447208666869753556070269031592204139184608794651 : Int) * 1099511627776 < ((1310124932389 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2458339158591054257462851353823548300749829164379167634819183634444643857891562844895732245251476499293353671010164147900584625470909122039785283386293669445918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G010082P02AtanPositive.lo) = N3.frac (1310124932389) 1099511627776 := root129_rdn_cert (1310124932389 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1310124932391 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17569415283809854416836800421231651542005930208915176792642845326058395360917985268846857854194739179850268669491363194314672542450505928899720717867789171579648453120721569657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2481672153693259807952178980910785170448415954137755387401954137035946007074789417691428446969876338793067845626223456825501784428026490475249764056649044605000089241839992831 rfl
  have hInt17 : (17569415283809854416836800421231651542005930208915176792642845326058395360917985268846857854194739179850268669491363194314672542450505928899720717867789171579648453120721569657 : Int) * 1099511627776 ≤ (1310124932391 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12263315839574911245522234008449135210711448142263229956825531830553088678830067114780261683912158937093101223026370883035517347682914262533468588469695147394999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G010082P02AtanPositive.hi) = N3.frac (1310124932391) 1099511627776 := root129_rup_cert (1310124932391 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082P02AtanValue.lo = N3.frac (1310124932389) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G010082P02AtanValue.hi = N3.frac (1310124932391) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1310124932389 : Int) * 1099511627776 = (1310124932389 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082P02AtanPositive.lo) = q11EdgeS004G010082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1310124932391 : Int) * 1099511627776 = (1310124932391 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082P02AtanPositive.hi) = q11EdgeS004G010082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082P02 : EV := ⟨⟨((111218559143 : Rat) / 1099511627776), ((27804639787 : Rat) / 274877906944)⟩, ⟨((1288057439959 : Rat) / 2199023255552), ((644028719981 : Rat) / 1099511627776)⟩, ⟨((1310124932389 : Rat) / 1099511627776), ((1310124932391 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G010082P02AtU_exact : edge q11EdgeS004G010082P02U q11EdgeS004G010082Y = q11EdgeS004G010082P02 := by
  refine q11Edge082_exact q11EdgeS004G010082P02U q11EdgeS004G010082Y q11EdgeS004G010082P02LogArgument q11EdgeS004G010082P02AtanArgument q11EdgeS004G010082P02LogValue q11EdgeS004G010082P02AtanValue q11EdgeS004G010082P02
    q11EdgeS004G010082P02LogArgument_exact q11EdgeS004G010082P02AtanArgument_exact q11EdgeS004G010082P02LogValue_exact q11EdgeS004G010082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P02U = N3.frac (143730121759308978229) (86133886866642605000) := rfl
  have hBridge5 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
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
  have hInt17 : 0 < (86133886866642605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86133886866642604999 rfl
  have hInt18 : (0 : Int) * 86133886866642605000 ≤ (143730121759308978229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143730121759308978229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082P02LogValue.lo = N3.frac (1288057439959) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G010082P02LogValue.hi = N3.frac (644028719981) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1288057439959 : Int) * (2199023255552 : Int) = (1288057439959 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.lo) = N3.frac (1288057439959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (644028719981 : Int) * (1099511627776 : Int) = (644028719981 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.hi) = N3.frac (644028719981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082P02AtanValue.lo = N3.frac (1310124932389) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G010082P02AtanValue.hi = N3.frac (1310124932391) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1288057439959 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-910965815593 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.lo) - (1 : Rat)) = N3.frac (-910965815593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (143730121759308978229 : Int) * (-910965815593 : Int) * (189410420310832077719165992960000 : Int) = (-130933227593750099392468465724797 : Int) * 86133886866642605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.lo) - (1 : Rat))) = N3.frac (-130933227593750099392468465724797) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (1310124932389 : Int) * (1183815126942700485744787456 : Int) = (938078757345251866100859375 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082P02AtanValue.lo) = N3.frac (938078757345251866100859375) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (189410420310832077719165992960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130933227593750099392468465724797 : Int) * 1183815126942700485744787456 + (938078757345251866100859375 : Int) * 189410420310832077719165992960000) * (189410420310832077719165992960000 : Int) = (19159373581490199183669034275203 : Int) * 189410420310832077719165992960000 * 1183815126942700485744787456 := rfl
  have hBridge57 : ((q11EdgeS004G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P02AtanValue.lo)) = N3.frac (19159373581490199183669034275203) (189410420310832077719165992960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((644028719981 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-455482907795 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.hi) - (1 : Rat)) = N3.frac (-455482907795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (18941042031083207771916599296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (143730121759308978229 : Int) * (-455482907795 : Int) * (18941042031083207771916599296000 : Int) = (-13093322759331890902719053879011 : Int) * 86133886866642605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.hi) - (1 : Rat))) = N3.frac (-13093322759331890902719053879011) (18941042031083207771916599296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (1310124932391 : Int) * (1183815126942700485744787456 : Int) = (938078757346683910838203125 : Int) * 17226777373328521 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082P02AtanValue.hi) = N3.frac (938078757346683910838203125) (1183815126942700485744787456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18941042031083207771916599296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1183815126942700485744787456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (18941042031083207771916599296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13093322759331890902719053879011 : Int) * 1183815126942700485744787456 + (938078757346683910838203125 : Int) * 18941042031083207771916599296000) * (18941042031083207771916599296000 : Int) = (1915937358215051670692196120989 : Int) * 18941042031083207771916599296000 * 1183815126942700485744787456 := rfl
  have hBridge77 : ((q11EdgeS004G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P02AtanValue.hi)) = N3.frac (1915937358215051670692196120989) (18941042031083207771916599296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (189410420310832077719165992960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (111218559143 : Int) * 189410420310832077719165992960000 ≤ (19159373581490199183669034275203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112014008875770739318305249558528 rfl
  have hInt80 : (19159373581490199183669034275203 : Int) * 1099511627776 < ((111218559143 : Int)+1) * 189410420310832077719165992960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77396411435061338400860743401471 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P02AtanValue.lo))) = N3.frac (111218559143) 1099511627776 := root129_rdn_cert (111218559143 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18941042031083207771916599296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((111218559148 : Int)-1) * 18941042031083207771916599296000 < (1915937358215051670692196120989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8039912247328485295573868478463 rfl
  have hInt84 : (1915937358215051670692196120989 : Int) * 1099511627776 ≤ (111218559148 : Int) * 18941042031083207771916599296000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10901129783754722476342730817536 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P02AtanValue.hi))) = N3.frac (111218559148) 1099511627776 := root129_rup_cert (111218559148 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082P02.g.lo = N3.frac (111218559143) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (111218559143 : Int) * 1099511627776 = (111218559143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P02AtanValue.lo))) = q11EdgeS004G010082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082P02.g.hi = N3.frac (27804639787) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (111218559148 : Int) * 274877906944 = (27804639787 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P02AtanValue.hi))) = q11EdgeS004G010082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082P02.l.lo = N3.frac (1288057439959) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1288057439959 : Int) * 2199023255552 = (1288057439959 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.lo) = q11EdgeS004G010082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082P02.l.hi = N3.frac (644028719981) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (644028719981 : Int) * 1099511627776 = (644028719981 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P02LogValue.hi) = q11EdgeS004G010082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082P02.a.lo = N3.frac (1310124932389) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1310124932389 : Int) * 1099511627776 = (1310124932389 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G010082P02AtanValue.lo = q11EdgeS004G010082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082P02.a.hi = N3.frac (1310124932391) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1310124932391 : Int) * 1099511627776 = (1310124932391 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G010082P02AtanValue.hi = q11EdgeS004G010082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082P02_exact : edge (q11EdgeS004G010082X - pinnedEdge 2) q11EdgeS004G010082Y = q11EdgeS004G010082P02 := by
  rw [q11EdgeS004G010082P02U_exact]
  exact q11EdgeS004G010082P02AtU_exact

end Li2Lean.P0.Q11Data
end
