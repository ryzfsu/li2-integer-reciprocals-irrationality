/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082P04U : Rat := ((8225083808185566872971 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082P04LogArgument : Rat := ((69309825255175991346606864971480235250366841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082P04AtanArgument : Rat := ((8225083808185566872971 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082P04U_exact : q11EdgeS003G012082X - pinnedEdge 4 = q11EdgeS003G012082P04U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 32 - (24 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (8225083808185566872971 : Int) * 5063226162868732645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G012082X - pinnedEdge 4) = N3.frac (8225083808185566872971) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082P04U = N3.frac (8225083808185566872971) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8225083808185566872971 : Int) * 5063226162868732645000 = (8225083808185566872971 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X - pinnedEdge 4) = q11EdgeS003G012082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082P04LogArgument_exact : q11EdgeS003G012082P04U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082P04LogArgument := by
  have hBridge1 : q11EdgeS003G012082P04U = N3.frac (8225083808185566872971) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8225083808185566872971 : Int) * (8225083808185566872971 : Int) * (25636259176358429956649613388488696025000000 : Int) = (67652003651676387028384364971480235250366841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082P04U * q11EdgeS003G012082P04U) = N3.frac (67652003651676387028384364971480235250366841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04U ^ 2) = (q11EdgeS003G012082P04U * q11EdgeS003G012082P04U) := pow_two q11EdgeS003G012082P04U
  have hBridge8 : (q11EdgeS003G012082P04U ^ 2) = N3.frac (67652003651676387028384364971480235250366841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((67652003651676387028384364971480235250366841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (69309825255175991346606864971480235250366841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082P04U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (69309825255175991346606864971480235250366841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082P04LogArgument = N3.frac (69309825255175991346606864971480235250366841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69309825255175991346606864971480235250366841 : Int) * 25636259176358429956649613388488696025000000 = (69309825255175991346606864971480235250366841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082P04U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082P04AtanArgument_exact : q11EdgeS003G012082P04U / q11EdgeS003G012082Y = q11EdgeS003G012082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G012082P04U = N3.frac (8225083808185566872971) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8225083808185566872971 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (8225083808185566872971 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082P04U / q11EdgeS003G012082Y) = N3.frac (8225083808185566872971) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082P04AtanArgument = N3.frac (8225083808185566872971) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8225083808185566872971 : Int) * 1287564213350000000000 = (8225083808185566872971 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082P04U / q11EdgeS003G012082Y) = q11EdgeS003G012082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082P04LogK : Int := 2
def q11EdgeS003G012082P04LogDown : Rat := ((743155995019 : Rat) / 1099511627776)
def q11EdgeS003G012082P04LogUp : Rat := ((185788998755 : Rat) / 274877906944)
def q11EdgeS003G012082P04LogY : Rat := ((-356355632757 : Rat) / 1842667622795)
theorem q11EdgeS003G012082P04LogK_exact : logRed q11EdgeS003G012082P04LogArgument = q11EdgeS003G012082P04LogK := by
  have hBridge1 : q11EdgeS003G012082P04LogArgument = N3.frac (69309825255175991346606864971480235250366841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8654844643902018311109386541114857670674761 : Int) * 69309825255175991346606864971480235250366841 + (-23399114736394012518066855870069436795016530 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082P04LogArgument.num = (69309825255175991346606864971480235250366841 : Int) ∧ q11EdgeS003G012082P04LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (8654844643902018311109386541114857670674761) (-23399114736394012518066855870069436795016530) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69309825255175991346606864971480235250366841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69309825255175991346606864971480235250366841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69309825255175991346606864971480235250366841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51272518352716859913299226776977392050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69309825255175991346606864971480235250366841 : Int) * 1 * (51272518352716859913299226776977392050000000 : Int) = (69309825255175991346606864971480235250366841 : Int) * 25636259176358429956649613388488696025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082P04LogArgument / pow2z (1 : Int)) = N3.frac (69309825255175991346606864971480235250366841) (51272518352716859913299226776977392050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51272518352716859913299226776977392050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51272518352716859913299226776977392049999999 rfl
  have hInt41 : (4 : Int) * 51272518352716859913299226776977392050000000 < (69309825255175991346606864971480235250366841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2839402354660534386623687806531137551100522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G012082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G012082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69309825255175991346606864971480235250366841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G012082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G012082P04LogDown_exact : rdn (q11EdgeS003G012082P04LogArgument / pow2z q11EdgeS003G012082P04LogK) = q11EdgeS003G012082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P04LogArgument = N3.frac (69309825255175991346606864971480235250366841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102545036705433719826598453553954784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69309825255175991346606864971480235250366841 : Int) * 1 * (102545036705433719826598453553954784100000000 : Int) = (69309825255175991346606864971480235250366841 : Int) * 25636259176358429956649613388488696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P04LogArgument / pow2z q11EdgeS003G012082P04LogK) = N3.frac (69309825255175991346606864971480235250366841) (102545036705433719826598453553954784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102545036705433719826598453553954784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (743155995019 : Int) * 102545036705433719826598453553954784100000000 ≤ (69309825255175991346606864971480235250366841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102195153171962426072544895971439851144975616 rfl
  have hInt18 : (69309825255175991346606864971480235250366841 : Int) * 1099511627776 < ((743155995019 : Int)+1) * 102545036705433719826598453553954784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349883533471293754053557582514932955024383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082P04LogArgument / pow2z q11EdgeS003G012082P04LogK)) = N3.frac (743155995019) 1099511627776 := root129_rdn_cert (743155995019 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P04LogDown = N3.frac (743155995019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (743155995019 : Int) * 1099511627776 = (743155995019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082P04LogArgument / pow2z q11EdgeS003G012082P04LogK)) = q11EdgeS003G012082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P04LogUp_exact : rup (q11EdgeS003G012082P04LogArgument / pow2z q11EdgeS003G012082P04LogK) = q11EdgeS003G012082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P04LogArgument = N3.frac (69309825255175991346606864971480235250366841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102545036705433719826598453553954784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69309825255175991346606864971480235250366841 : Int) * 1 * (102545036705433719826598453553954784100000000 : Int) = (69309825255175991346606864971480235250366841 : Int) * 25636259176358429956649613388488696025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P04LogArgument / pow2z q11EdgeS003G012082P04LogK) = N3.frac (69309825255175991346606864971480235250366841) (102545036705433719826598453553954784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102545036705433719826598453553954784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((743155995020 : Int)-1) * 102545036705433719826598453553954784100000000 < (69309825255175991346606864971480235250366841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102195153171962426072544895971439851144975615 rfl
  have hInt18 : (69309825255175991346606864971480235250366841 : Int) * 1099511627776 ≤ (743155995020 : Int) * 102545036705433719826598453553954784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349883533471293754053557582514932955024384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082P04LogArgument / pow2z q11EdgeS003G012082P04LogK)) = N3.frac (743155995020) 1099511627776 := root129_rup_cert (743155995020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P04LogUp = N3.frac (185788998755) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (743155995020 : Int) * 274877906944 = (185788998755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082P04LogArgument / pow2z q11EdgeS003G012082P04LogK)) = q11EdgeS003G012082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P04LogY_exact : logCoordinate q11EdgeS003G012082P04LogDown = q11EdgeS003G012082P04LogY := by
  have hBridge1 : q11EdgeS003G012082P04LogDown = N3.frac (743155995019) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((743155995019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-356355632757 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082P04LogDown - (1 : Rat)) = N3.frac (-356355632757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((743155995019 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1842667622795 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082P04LogDown + (1 : Rat)) = N3.frac (1842667622795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-356355632757 : Int) * 1099511627776 * (1842667622795 : Int) = (-356355632757 : Int) * 1099511627776 * (1842667622795 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082P04LogDown - (1 : Rat)) / (q11EdgeS003G012082P04LogDown + (1 : Rat))) = N3.frac (-356355632757) (1842667622795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082P04LogDown = ((q11EdgeS003G012082P04LogDown - (1 : Rat)) / (q11EdgeS003G012082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082P04LogDown = N3.frac (-356355632757) (1842667622795) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt23 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-356355632757 : Int) * 1842667622795 = (-356355632757 : Int) * 1842667622795 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082P04LogDown = q11EdgeS003G012082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082P04LogH0 : Rat := ((35193690725839368107075973080490003558036478591648262513830862314241337771693279490842983672208263553355067698141464142059068 : Rat) / 34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125)
def q11EdgeS003G012082P04LogH1 : Rat := ((10470485537579448249793692120926799959776642031378061470615040970113344345063107485052183823366934221 : Rat) / 30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375)
def q11EdgeS003G012082P04LogH2 : Rat := ((619428283425399751027501549668163369183258894007978198479799719831102694368 : Rat) / 3014204786398505157635953755851789990404301579580448313975003955519083703125)
def q11EdgeS003G012082P04LogH3 : Rat := ((130619834214952555242867391886826097590028623273607 : Rat) / 887725602080811111642549705094370022910937794248125)
def q11EdgeS003G012082P04LogH4 : Rat := ((38492567682045517102521716 : Rat) / 336146972841600663957590475)
def q11EdgeS003G012082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P04LogP1 : Rat := ((126989336997641851421049 : Rat) / 3395423968096976403612025)
def q11EdgeS003G012082P04LogP2 : Rat := ((16126291711100649550828601573746408620680260401 : Rat) / 11528903923127417034318827338887922375466724600625)
def q11EdgeS003G012082P04LogP3 : Rat := ((2047867092623238834846790627516793513625574101592247204944445212580649 : Rat) / 39145516706474092956311087738334934940315604929616211869805246175572515625)
def q11EdgeS003G012082P04LogP4 : Rat := ((260057284351513515555496431812938528363130369223525875072436913125662230400764867453168680801 : Rat) / 132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625)
def q11EdgeS003G012082P04LogP5 : Rat := ((33024502121205922571392300855517507594532588772945722589507181084574598463658497382460392500675443341827022533580249 : Rat) / 451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625)
def q11EdgeS003G012082P04LogP6 : Rat := ((4193759629049157065066757421072527391214177401068272474115458870150368966963211760701452959001541674432168466199224749077299280142329261201 : Rat) / 1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625)
theorem q11EdgeS003G012082P04LogH6_exact : hsum (q11EdgeS003G012082P04LogY ^ 2) 6 0 = q11EdgeS003G012082P04LogH6 := by
  have hBridge1 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt2 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge6 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge8 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082P04LogH5_exact : hsum (q11EdgeS003G012082P04LogY ^ 2) 5 1 = q11EdgeS003G012082P04LogH5 := by
  have hBridge1 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt2 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge6 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge8 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126989336997641851421049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3395423968096976403612025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH6)) = q11EdgeS003G012082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 5 0 q11EdgeS003G012082P04LogH6 q11EdgeS003G012082P04LogH5 q11EdgeS003G012082P04LogH6_exact hBridge32
theorem q11EdgeS003G012082P04LogH4_exact : hsum (q11EdgeS003G012082P04LogY ^ 2) 4 2 = q11EdgeS003G012082P04LogH4 := by
  have hBridge1 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt2 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge6 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge8 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P04LogH4 = N3.frac (38492567682045517102521716) (336146972841600663957590475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37349663649066740439732275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126989336997641851421049 : Int) * (1 : Int) * (37349663649066740439732275 : Int) = (126989336997641851421049 : Int) * 3395423968096976403612025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH5) = N3.frac (126989336997641851421049) (37349663649066740439732275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37349663649066740439732275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336146972841600663957590475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37349663649066740439732275 + (126989336997641851421049 : Int) * 9) * (336146972841600663957590475 : Int) = (38492567682045517102521716 : Int) * 9 * 37349663649066740439732275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH5)) = N3.frac (38492567682045517102521716) (336146972841600663957590475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336146972841600663957590475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336146972841600663957590475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38492567682045517102521716 : Int) * 336146972841600663957590475 = (38492567682045517102521716 : Int) * 336146972841600663957590475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH5)) = q11EdgeS003G012082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 4 1 q11EdgeS003G012082P04LogH5 q11EdgeS003G012082P04LogH4 q11EdgeS003G012082P04LogH5_exact hBridge32
theorem q11EdgeS003G012082P04LogH3_exact : hsum (q11EdgeS003G012082P04LogY ^ 2) 3 3 = q11EdgeS003G012082P04LogH3 := by
  have hBridge1 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt2 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge6 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge8 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P04LogH3 = N3.frac (130619834214952555242867391886826097590028623273607) (887725602080811111642549705094370022910937794248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P04LogH4 = N3.frac (38492567682045517102521716) (336146972841600663957590475) := rfl
  have hInt19 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336146972841600663957590475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126817943154401587377507100727767146130133970606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126989336997641851421049 : Int) * (38492567682045517102521716 : Int) * (126817943154401587377507100727767146130133970606875 : Int) = (543127294364423980765755879865564494270664666676 : Int) * 3395423968096976403612025 * 336146972841600663957590475 := rfl
  have hBridge23 : ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH4) = N3.frac (543127294364423980765755879865564494270664666676) (126817943154401587377507100727767146130133970606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126817943154401587377507100727767146130133970606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (887725602080811111642549705094370022910937794248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126817943154401587377507100727767146130133970606875 + (543127294364423980765755879865564494270664666676 : Int) * 7) * (887725602080811111642549705094370022910937794248125 : Int) = (130619834214952555242867391886826097590028623273607 : Int) * 7 * 126817943154401587377507100727767146130133970606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH4)) = N3.frac (130619834214952555242867391886826097590028623273607) (887725602080811111642549705094370022910937794248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (887725602080811111642549705094370022910937794248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (887725602080811111642549705094370022910937794248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130619834214952555242867391886826097590028623273607 : Int) * 887725602080811111642549705094370022910937794248125 = (130619834214952555242867391886826097590028623273607 : Int) * 887725602080811111642549705094370022910937794248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH4)) = q11EdgeS003G012082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 3 2 q11EdgeS003G012082P04LogH4 q11EdgeS003G012082P04LogH3 q11EdgeS003G012082P04LogH4_exact hBridge32
theorem q11EdgeS003G012082P04LogH2_exact : hsum (q11EdgeS003G012082P04LogY ^ 2) 2 4 = q11EdgeS003G012082P04LogH2 := by
  have hBridge1 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt2 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge6 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge8 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P04LogH2 = N3.frac (619428283425399751027501549668163369183258894007978198479799719831102694368) (3014204786398505157635953755851789990404301579580448313975003955519083703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P04LogH3 = N3.frac (130619834214952555242867391886826097590028623273607) (887725602080811111642549705094370022910937794248125) := rfl
  have hInt19 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (887725602080811111642549705094370022910937794248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3014204786398505157635953755851789990404301579580448313975003955519083703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126989336997641851421049 : Int) * (130619834214952555242867391886826097590028623273607 : Int) * (3014204786398505157635953755851789990404301579580448313975003955519083703125 : Int) = (16587326145698719500310798497805371102398578091888535684798928727285953743 : Int) * 3395423968096976403612025 * 887725602080811111642549705094370022910937794248125 := rfl
  have hBridge23 : ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH3) = N3.frac (16587326145698719500310798497805371102398578091888535684798928727285953743) (3014204786398505157635953755851789990404301579580448313975003955519083703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3014204786398505157635953755851789990404301579580448313975003955519083703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3014204786398505157635953755851789990404301579580448313975003955519083703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3014204786398505157635953755851789990404301579580448313975003955519083703125 + (16587326145698719500310798497805371102398578091888535684798928727285953743 : Int) * 5) * (3014204786398505157635953755851789990404301579580448313975003955519083703125 : Int) = (619428283425399751027501549668163369183258894007978198479799719831102694368 : Int) * 5 * 3014204786398505157635953755851789990404301579580448313975003955519083703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH3)) = N3.frac (619428283425399751027501549668163369183258894007978198479799719831102694368) (3014204786398505157635953755851789990404301579580448313975003955519083703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3014204786398505157635953755851789990404301579580448313975003955519083703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3014204786398505157635953755851789990404301579580448313975003955519083703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (619428283425399751027501549668163369183258894007978198479799719831102694368 : Int) * 3014204786398505157635953755851789990404301579580448313975003955519083703125 = (619428283425399751027501549668163369183258894007978198479799719831102694368 : Int) * 3014204786398505157635953755851789990404301579580448313975003955519083703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH3)) = q11EdgeS003G012082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 2 3 q11EdgeS003G012082P04LogH3 q11EdgeS003G012082P04LogH2 q11EdgeS003G012082P04LogH3_exact hBridge32
theorem q11EdgeS003G012082P04LogH1_exact : hsum (q11EdgeS003G012082P04LogY ^ 2) 1 5 = q11EdgeS003G012082P04LogH1 := by
  have hBridge1 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt2 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge6 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge8 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P04LogH1 = N3.frac (10470485537579448249793692120926799959776642031378061470615040970113344345063107485052183823366934221) (30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P04LogH2 = N3.frac (619428283425399751027501549668163369183258894007978198479799719831102694368) (3014204786398505157635953755851789990404301579580448313975003955519083703125) := rfl
  have hInt19 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3014204786398505157635953755851789990404301579580448313975003955519083703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10234503176490111551543814640318815886940246985413719041248040584323737081866386031261549562780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126989336997641851421049 : Int) * (619428283425399751027501549668163369183258894007978198479799719831102694368 : Int) * (10234503176490111551543814640318815886940246985413719041248040584323737081866386031261549562780078125 : Int) = (78660787029778899416625826869328024278798348654780809789000128596535754398907151263544753528952032 : Int) * 3395423968096976403612025 * 3014204786398505157635953755851789990404301579580448313975003955519083703125 := rfl
  have hBridge23 : ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH2) = N3.frac (78660787029778899416625826869328024278798348654780809789000128596535754398907151263544753528952032) (10234503176490111551543814640318815886940246985413719041248040584323737081866386031261549562780078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10234503176490111551543814640318815886940246985413719041248040584323737081866386031261549562780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10234503176490111551543814640318815886940246985413719041248040584323737081866386031261549562780078125 + (78660787029778899416625826869328024278798348654780809789000128596535754398907151263544753528952032 : Int) * 3) * (30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375 : Int) = (10470485537579448249793692120926799959776642031378061470615040970113344345063107485052183823366934221 : Int) * 3 * 10234503176490111551543814640318815886940246985413719041248040584323737081866386031261549562780078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH2)) = N3.frac (10470485537579448249793692120926799959776642031378061470615040970113344345063107485052183823366934221) (30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10470485537579448249793692120926799959776642031378061470615040970113344345063107485052183823366934221 : Int) * 30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375 = (10470485537579448249793692120926799959776642031378061470615040970113344345063107485052183823366934221 : Int) * 30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH2)) = q11EdgeS003G012082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 1 4 q11EdgeS003G012082P04LogH2 q11EdgeS003G012082P04LogH1 q11EdgeS003G012082P04LogH2_exact hBridge32
theorem q11EdgeS003G012082P04LogH0_exact : hsum (q11EdgeS003G012082P04LogY ^ 2) 0 6 = q11EdgeS003G012082P04LogH0 := by
  have hBridge1 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt2 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge6 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge8 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P04LogH0 = N3.frac (35193690725839368107075973080490003558036478591648262513830862314241337771693279490842983672208263553355067698141464142059068) (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P04LogH1 = N3.frac (10470485537579448249793692120926799959776642031378061470615040970113344345063107485052183823366934221) (30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375) := rfl
  have hInt19 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126989336997641851421049 : Int) * (10470485537579448249793692120926799959776642031378061470615040970113344345063107485052183823366934221 : Int) * (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 : Int) = (443213338820203919158580458673368171089925100358931363377664080471120809708207938419267178474400035230083170359502452605943 : Int) * 3395423968096976403612025 * 30703509529470334654631443920956447660820740956241157123744121752971211245599158093784648688340234375 := rfl
  have hBridge23 : ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH1) = N3.frac (443213338820203919158580458673368171089925100358931363377664080471120809708207938419267178474400035230083170359502452605943) (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 + (443213338820203919158580458673368171089925100358931363377664080471120809708207938419267178474400035230083170359502452605943 : Int) * 1) * (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 : Int) = (35193690725839368107075973080490003558036478591648262513830862314241337771693279490842983672208263553355067698141464142059068 : Int) * 1 * 34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH1)) = N3.frac (35193690725839368107075973080490003558036478591648262513830862314241337771693279490842983672208263553355067698141464142059068) (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35193690725839368107075973080490003558036478591648262513830862314241337771693279490842983672208263553355067698141464142059068 : Int) * 34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 = (35193690725839368107075973080490003558036478591648262513830862314241337771693279490842983672208263553355067698141464142059068 : Int) * 34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P04LogY ^ 2) * q11EdgeS003G012082P04LogH1)) = q11EdgeS003G012082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 0 5 q11EdgeS003G012082P04LogH1 q11EdgeS003G012082P04LogH0 q11EdgeS003G012082P04LogH1_exact hBridge32
theorem q11EdgeS003G012082P04LogP0_exact : (q11EdgeS003G012082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P04LogP0 := by
  have hBridge1 : q11EdgeS003G012082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082P04LogP1_exact : (q11EdgeS003G012082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P04LogP1 := by
  have hBridge1 : q11EdgeS003G012082P04LogP1 = N3.frac (126989336997641851421049) (3395423968096976403612025) := rfl
  have hBridge2 : q11EdgeS003G012082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt4 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge8 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge10 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (126989336997641851421049 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1 * 3395423968096976403612025 := rfl
  have hBridge15 : (q11EdgeS003G012082P04LogP0 * (q11EdgeS003G012082P04LogY ^ 2)) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126989336997641851421049 : Int) * 3395423968096976403612025 = (126989336997641851421049 : Int) * 3395423968096976403612025 := rfl
  have hBridge19 : (q11EdgeS003G012082P04LogP0 * (q11EdgeS003G012082P04LogY ^ 2)) = q11EdgeS003G012082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 0 q11EdgeS003G012082P04LogP0 q11EdgeS003G012082P04LogP1 q11EdgeS003G012082P04LogP0_exact hBridge19
theorem q11EdgeS003G012082P04LogP2_exact : (q11EdgeS003G012082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P04LogP2 := by
  have hBridge1 : q11EdgeS003G012082P04LogP2 = N3.frac (16126291711100649550828601573746408620680260401) (11528903923127417034318827338887922375466724600625) := rfl
  have hBridge2 : q11EdgeS003G012082P04LogP1 = N3.frac (126989336997641851421049) (3395423968096976403612025) := rfl
  have hBridge3 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt4 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge8 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge10 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge9.trans hBridge8
  have hInt11 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11528903923127417034318827338887922375466724600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126989336997641851421049 : Int) * (126989336997641851421049 : Int) * (11528903923127417034318827338887922375466724600625 : Int) = (16126291711100649550828601573746408620680260401 : Int) * 3395423968096976403612025 * 3395423968096976403612025 := rfl
  have hBridge15 : (q11EdgeS003G012082P04LogP1 * (q11EdgeS003G012082P04LogY ^ 2)) = N3.frac (16126291711100649550828601573746408620680260401) (11528903923127417034318827338887922375466724600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11528903923127417034318827338887922375466724600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11528903923127417034318827338887922375466724600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16126291711100649550828601573746408620680260401 : Int) * 11528903923127417034318827338887922375466724600625 = (16126291711100649550828601573746408620680260401 : Int) * 11528903923127417034318827338887922375466724600625 := rfl
  have hBridge19 : (q11EdgeS003G012082P04LogP1 * (q11EdgeS003G012082P04LogY ^ 2)) = q11EdgeS003G012082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 1 q11EdgeS003G012082P04LogP1 q11EdgeS003G012082P04LogP2 q11EdgeS003G012082P04LogP1_exact hBridge19
theorem q11EdgeS003G012082P04LogP3_exact : (q11EdgeS003G012082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P04LogP3 := by
  have hBridge1 : q11EdgeS003G012082P04LogP3 = N3.frac (2047867092623238834846790627516793513625574101592247204944445212580649) (39145516706474092956311087738334934940315604929616211869805246175572515625) := rfl
  have hBridge2 : q11EdgeS003G012082P04LogP2 = N3.frac (16126291711100649550828601573746408620680260401) (11528903923127417034318827338887922375466724600625) := rfl
  have hBridge3 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt4 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge8 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge10 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge9.trans hBridge8
  have hInt11 : (11528903923127417034318827338887922375466724600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39145516706474092956311087738334934940315604929616211869805246175572515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16126291711100649550828601573746408620680260401 : Int) * (126989336997641851421049 : Int) * (39145516706474092956311087738334934940315604929616211869805246175572515625 : Int) = (2047867092623238834846790627516793513625574101592247204944445212580649 : Int) * 11528903923127417034318827338887922375466724600625 * 3395423968096976403612025 := rfl
  have hBridge15 : (q11EdgeS003G012082P04LogP2 * (q11EdgeS003G012082P04LogY ^ 2)) = N3.frac (2047867092623238834846790627516793513625574101592247204944445212580649) (39145516706474092956311087738334934940315604929616211869805246175572515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39145516706474092956311087738334934940315604929616211869805246175572515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39145516706474092956311087738334934940315604929616211869805246175572515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2047867092623238834846790627516793513625574101592247204944445212580649 : Int) * 39145516706474092956311087738334934940315604929616211869805246175572515625 = (2047867092623238834846790627516793513625574101592247204944445212580649 : Int) * 39145516706474092956311087738334934940315604929616211869805246175572515625 := rfl
  have hBridge19 : (q11EdgeS003G012082P04LogP2 * (q11EdgeS003G012082P04LogY ^ 2)) = q11EdgeS003G012082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 2 q11EdgeS003G012082P04LogP2 q11EdgeS003G012082P04LogP3 q11EdgeS003G012082P04LogP2_exact hBridge19
theorem q11EdgeS003G012082P04LogP4_exact : (q11EdgeS003G012082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P04LogP4 := by
  have hBridge1 : q11EdgeS003G012082P04LogP4 = N3.frac (260057284351513515555496431812938528363130369223525875072436913125662230400764867453168680801) (132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625) := rfl
  have hBridge2 : q11EdgeS003G012082P04LogP3 = N3.frac (2047867092623238834846790627516793513625574101592247204944445212580649) (39145516706474092956311087738334934940315604929616211869805246175572515625) := rfl
  have hBridge3 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt4 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge8 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge10 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge9.trans hBridge8
  have hInt11 : (39145516706474092956311087738334934940315604929616211869805246175572515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2047867092623238834846790627516793513625574101592247204944445212580649 : Int) * (126989336997641851421049 : Int) * (132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625 : Int) = (260057284351513515555496431812938528363130369223525875072436913125662230400764867453168680801 : Int) * 39145516706474092956311087738334934940315604929616211869805246175572515625 * 3395423968096976403612025 := rfl
  have hBridge15 : (q11EdgeS003G012082P04LogP3 * (q11EdgeS003G012082P04LogY ^ 2)) = N3.frac (260057284351513515555496431812938528363130369223525875072436913125662230400764867453168680801) (132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260057284351513515555496431812938528363130369223525875072436913125662230400764867453168680801 : Int) * 132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625 = (260057284351513515555496431812938528363130369223525875072436913125662230400764867453168680801 : Int) * 132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625 := rfl
  have hBridge19 : (q11EdgeS003G012082P04LogP3 * (q11EdgeS003G012082P04LogY ^ 2)) = q11EdgeS003G012082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 3 q11EdgeS003G012082P04LogP3 q11EdgeS003G012082P04LogP4 q11EdgeS003G012082P04LogP3_exact hBridge19
theorem q11EdgeS003G012082P04LogP5_exact : (q11EdgeS003G012082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P04LogP5 := by
  have hBridge1 : q11EdgeS003G012082P04LogP5 = N3.frac (33024502121205922571392300855517507594532588772945722589507181084574598463658497382460392500675443341827022533580249) (451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625) := rfl
  have hBridge2 : q11EdgeS003G012082P04LogP4 = N3.frac (260057284351513515555496431812938528363130369223525875072436913125662230400764867453168680801) (132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625) := rfl
  have hBridge3 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt4 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge8 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge10 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge9.trans hBridge8
  have hInt11 : (132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (260057284351513515555496431812938528363130369223525875072436913125662230400764867453168680801 : Int) * (126989336997641851421049 : Int) * (451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625 : Int) = (33024502121205922571392300855517507594532588772945722589507181084574598463658497382460392500675443341827022533580249 : Int) * 132915625668702747422646943380763842687535675135243104431792734861347234829433584821578565750390625 * 3395423968096976403612025 := rfl
  have hBridge15 : (q11EdgeS003G012082P04LogP4 * (q11EdgeS003G012082P04LogY ^ 2)) = N3.frac (33024502121205922571392300855517507594532588772945722589507181084574598463658497382460392500675443341827022533580249) (451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33024502121205922571392300855517507594532588772945722589507181084574598463658497382460392500675443341827022533580249 : Int) * 451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625 = (33024502121205922571392300855517507594532588772945722589507181084574598463658497382460392500675443341827022533580249 : Int) * 451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625 := rfl
  have hBridge19 : (q11EdgeS003G012082P04LogP4 * (q11EdgeS003G012082P04LogY ^ 2)) = q11EdgeS003G012082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 4 q11EdgeS003G012082P04LogP4 q11EdgeS003G012082P04LogP5 q11EdgeS003G012082P04LogP4_exact hBridge19
theorem q11EdgeS003G012082P04LogP6_exact : (q11EdgeS003G012082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P04LogP6 := by
  have hBridge1 : q11EdgeS003G012082P04LogP6 = N3.frac (4193759629049157065066757421072527391214177401068272474115458870150368966963211760701452959001541674432168466199224749077299280142329261201) (1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625) := rfl
  have hBridge2 : q11EdgeS003G012082P04LogP5 = N3.frac (33024502121205922571392300855517507594532588772945722589507181084574598463658497382460392500675443341827022533580249) (451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625) := rfl
  have hBridge3 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hInt4 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge8 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge10 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge9.trans hBridge8
  have hInt11 : (451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33024502121205922571392300855517507594532588772945722589507181084574598463658497382460392500675443341827022533580249 : Int) * (126989336997641851421049 : Int) * (1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625 : Int) = (4193759629049157065066757421072527391214177401068272474115458870150368966963211760701452959001541674432168466199224749077299280142329261201 : Int) * 451304901130119015427498605478138121908396798588173131824067509529483337168637292888619694723816409326298500360804697265625 * 3395423968096976403612025 := rfl
  have hBridge15 : (q11EdgeS003G012082P04LogP5 * (q11EdgeS003G012082P04LogY ^ 2)) = N3.frac (4193759629049157065066757421072527391214177401068272474115458870150368966963211760701452959001541674432168466199224749077299280142329261201) (1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4193759629049157065066757421072527391214177401068272474115458870150368966963211760701452959001541674432168466199224749077299280142329261201 : Int) * 1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625 = (4193759629049157065066757421072527391214177401068272474115458870150368966963211760701452959001541674432168466199224749077299280142329261201 : Int) * 1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625 := rfl
  have hBridge19 : (q11EdgeS003G012082P04LogP5 * (q11EdgeS003G012082P04LogY ^ 2)) = q11EdgeS003G012082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04LogY ^ 2) 5 q11EdgeS003G012082P04LogP5 q11EdgeS003G012082P04LogP6 q11EdgeS003G012082P04LogP5_exact hBridge19
def q11EdgeS003G012082P04LogPositive : QI := ⟨((34173472517 : Rat) / 34359738368), ((1093551122965 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P04LogPositive_exact : logPos q11EdgeS003G012082P04LogArgument q11EdgeS003G012082P04LogK = q11EdgeS003G012082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082P04LogArgument q11EdgeS003G012082P04LogK q11EdgeS003G012082P04LogDown q11EdgeS003G012082P04LogUp q11EdgeS003G012082P04LogY q11EdgeS003G012082P04LogH0 q11EdgeS003G012082P04LogP6 q11EdgeS003G012082P04LogPositive
    q11EdgeS003G012082P04LogDown_exact q11EdgeS003G012082P04LogUp_exact q11EdgeS003G012082P04LogY_exact q11EdgeS003G012082P04LogH0_exact q11EdgeS003G012082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P04LogDown = N3.frac (743155995019) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P04LogUp = N3.frac (185788998755) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G012082P04LogY = N3.frac (-356355632757) (1842667622795) := rfl
  have hBridge7 : q11EdgeS003G012082P04LogH0 = N3.frac (35193690725839368107075973080490003558036478591648262513830862314241337771693279490842983672208263553355067698141464142059068) (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125) := rfl
  have hBridge8 : q11EdgeS003G012082P04LogP6 = N3.frac (4193759629049157065066757421072527391214177401068272474115458870150368966963211760701452959001541674432168466199224749077299280142329261201) (1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (743155995019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743155995018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1842667622795 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842667622794 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-356355632757 : Int) * 1 < (0 : Int) * 1842667622795 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356355632756 rfl
  have hBridge16 : q11EdgeS003G012082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G012082P04LogY) = N3.frac (356355632757) (1842667622795) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-356355632757) (1842667622795))
  have hInt18 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-356355632757 : Int) * (35193690725839368107075973080490003558036478591648262513830862314241337771693279490842983672208263553355067698141464142059068 : Int) * (64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375 : Int) = (-12541469927660650631738103716169513709537270701014900803695840404066417294037923016283802233843595234040066379863772927241885314009690476 : Int) * 1842667622795 * 34750477387019164187917392621816635386946553491289331150453198233770216961985071552423716493733863518124984527781961689453125 := rfl
  have hBridge22 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0) = N3.frac (-12541469927660650631738103716169513709537270701014900803695840404066417294037923016283802233843595234040066379863772927241885314009690476) (64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12541469927660650631738103716169513709537270701014900803695840404066417294037923016283802233843595234040066379863772927241885314009690476 : Int) * (64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375 : Int) = (-25082939855321301263476207432339027419074541402029801607391680808132834588075846032567604467687190468080132759727545854483770628019380952 : Int) * 1 * 64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0)) = N3.frac (-25082939855321301263476207432339027419074541402029801607391680808132834588075846032567604467687190468080132759727545854483770628019380952) (64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2823651309004688959491474597389641684936017366039119408797869503988912458417931770470422985290654220955565386733069703875446412152043608698309610466893310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356355632757 : Int) * (4193759629049157065066757421072527391214177401068272474115458870150368966963211760701452959001541674432168466199224749077299280142329261201 : Int) * (2823651309004688959491474597389641684936017366039119408797869503988912458417931770470422985290654220955565386733069703875446412152043608698309610466893310546875 : Int) = (1494469866240573964179341361232525984085342670266934005270300249547843032959191755725750335374264362330780682448046902280295536879780348895118684761157 : Int) * 1842667622795 * 1532371478216842317919169990519267691606077154598360914213845440427945682586978756179487954408720433467643923319716736649900068909645742890869140625 := rfl
  have hBridge32 : ((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) = N3.frac (1494469866240573964179341361232525984085342670266934005270300249547843032959191755725750335374264362330780682448046902280295536879780348895118684761157) (2823651309004688959491474597389641684936017366039119408797869503988912458417931770470422985290654220955565386733069703875446412152043608698309610466893310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1842667622795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-356355632757 : Int) * (-356355632757 : Int) * (3395423968096976403612025 : Int) = (126989336997641851421049 : Int) * 1842667622795 * 1842667622795 := rfl
  have hBridge37 : (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) = N3.frac (126989336997641851421049) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G012082P04LogY ^ 2) = (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogY) := pow_two q11EdgeS003G012082P04LogY
  have hBridge39 : (q11EdgeS003G012082P04LogY ^ 2) = N3.frac (126989336997641851421049) (3395423968096976403612025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3395423968096976403612025 - (126989336997641851421049 : Int) * 1) * (3395423968096976403612025 : Int) = (3268434631099334552190976 : Int) * 1 * 3395423968096976403612025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2)) = N3.frac (3268434631099334552190976) (3395423968096976403612025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2823651309004688959491474597389641684936017366039119408797869503988912458417931770470422985290654220955565386733069703875446412152043608698309610466893310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3395423968096976403612025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2718046350386222906876025746303452294241534743724050244311699174672242451908040475995692398439816434167553475644985128609092319185098369271962848460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3268434631099334552190976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1494469866240573964179341361232525984085342670266934005270300249547843032959191755725750335374264362330780682448046902280295536879780348895118684761157 : Int) * 3395423968096976403612025 * (2718046350386222906876025746303452294241534743724050244311699174672242451908040475995692398439816434167553475644985128609092319185098369271962848460800000000000 : Int) = (1494469866240573964179341361232525984085342670266934005270300249547843032959191755725750335374264362330780682448046902280295536879780348895118684761157 : Int) * 2823651309004688959491474597389641684936017366039119408797869503988912458417931770470422985290654220955565386733069703875446412152043608698309610466893310546875 * (3268434631099334552190976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2))) = N3.frac (1494469866240573964179341361232525984085342670266934005270300249547843032959191755725750335374264362330780682448046902280295536879780348895118684761157) (2718046350386222906876025746303452294241534743724050244311699174672242451908040475995692398439816434167553475644985128609092319185098369271962848460800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2718046350386222906876025746303452294241534743724050244311699174672242451908040475995692398439816434167553475644985128609092319185098369271962848460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1359023175193111453438012873151726147120767371862025122155849587336121225954020237997846199219908217083776737822492564304546159592549184635981424230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1494469866240573964179341361232525984085342670266934005270300249547843032959191755725750335374264362330780682448046902280295536879780348895118684761157 : Int) * (1359023175193111453438012873151726147120767371862025122155849587336121225954020237997846199219908217083776737822492564304546159592549184635981424230400000000000 : Int) = (1494469866240573964179341361232525984085342670266934005270300249547843032959191755725750335374264362330780682448046902280295536879780348895118684761157 : Int) * 1 * 2718046350386222906876025746303452294241534743724050244311699174672242451908040475995692398439816434167553475644985128609092319185098369271962848460800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2)))) = N3.frac (1494469866240573964179341361232525984085342670266934005270300249547843032959191755725750335374264362330780682448046902280295536879780348895118684761157) (1359023175193111453438012873151726147120767371862025122155849587336121225954020237997846199219908217083776737822492564304546159592549184635981424230400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G012082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G012082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G012082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G012082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((185788998755 : Int) * 1099511627776 - (743155995019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G012082P04LogUp - q11EdgeS003G012082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (743155995019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (743155995019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (743155995019 : Int) = (1 : Int) * 1099511627776 * (743155995019 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G012082P04LogUp - q11EdgeS003G012082P04LogDown) / q11EdgeS003G012082P04LogDown) = N3.frac (1) (743155995019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1359023175193111453438012873151726147120767371862025122155849587336121225954020237997846199219908217083776737822492564304546159592549184635981424230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (20928956897973916382945398246536582665659817526675186881200083644976266879691911665166831467986586543090161762466385490290010857725257443394113933148160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25082939855321301263476207432339027419074541402029801607391680808132834588075846032567604467687190468080132759727545854483770628019380952 : Int) * 1359023175193111453438012873151726147120767371862025122155849587336121225954020237997846199219908217083776737822492564304546159592549184635981424230400000000000 - (1494469866240573964179341361232525984085342670266934005270300249547843032959191755725750335374264362330780682448046902280295536879780348895118684761157 : Int) * 64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375) * (20928956897973916382945398246536582665659817526675186881200083644976266879691911665166831467986586543090161762466385490290010857725257443394113933148160000000000 : Int) = (-8198194950306223268073960809888932003721488242936813241392753379833883733960564861749403759862313862002945416601777726705459634268100666589567887548916025390733 : Int) * 64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375 * 1359023175193111453438012873151726147120767371862025122155849587336121225954020237997846199219908217083776737822492564304546159592549184635981424230400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2))))) = N3.frac (-8198194950306223268073960809888932003721488242936813241392753379833883733960564861749403759862313862002945416601777726705459634268100666589567887548916025390733) (20928956897973916382945398246536582665659817526675186881200083644976266879691911665166831467986586543090161762466385490290010857725257443394113933148160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G012082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (20928956897973916382945398246536582665659817526675186881200083644976266879691911665166831467986586543090161762466385490290010857725257443394113933148160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8198194950306223268073960809888932003721488242936813241392753379833883733960564861749403759862313862002945416601777726705459634268100666589567887548916025390733 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 20928956897973916382945398246536582665659817526675186881200083644976266879691911665166831467986586543090161762466385490290010857725257443394113933148160000000000) * (1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000 : Int) = (1016381835033020260387547225885054445571431373612671789786948581426988158640437728927289860607722554339322552243436046430422936668909419644640097803046592037756914463303 : Int) * 20928956897973916382945398246536582665659817526675186881200083644976266879691911665166831467986586543090161762466385490290010857725257443394113933148160000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2))))) + ((q11EdgeS003G012082P04LogK : Rat) * L2.lo)) = N3.frac (1016381835033020260387547225885054445571431373612671789786948581426988158640437728927289860607722554339322552243436046430422936668909419644640097803046592037756914463303) (1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1359023175193111453438012873151726147120767371862025122155849587336121225954020237997846199219908217083776737822492564304546159592549184635981424230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25082939855321301263476207432339027419074541402029801607391680808132834588075846032567604467687190468080132759727545854483770628019380952 : Int) * 1359023175193111453438012873151726147120767371862025122155849587336121225954020237997846199219908217083776737822492564304546159592549184635981424230400000000000 + (1494469866240573964179341361232525984085342670266934005270300249547843032959191755725750335374264362330780682448046902280295536879780348895118684761157 : Int) * 64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375) * (104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000 : Int) = (-40990974521382756939321413565826090388798439665541294985855930087543180239434997233031488417546017662378015284068663536528075220174990653461665707896302673735487 : Int) * 64033579557730006465257538524277531982850080695512419570551137276326258379612418681782589892087610802334340635504142980386351867333984375 * 1359023175193111453438012873151726147120767371862025122155849587336121225954020237997846199219908217083776737822492564304546159592549184635981424230400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2))))) = N3.frac (-40990974521382756939321413565826090388798439665541294985855930087543180239434997233031488417546017662378015284068663536528075220174990653461665707896302673735487) (104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743155995019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-40990974521382756939321413565826090388798439665541294985855930087543180239434997233031488417546017662378015284068663536528075220174990653461665707896302673735487 : Int) * 743155995019 + (1 : Int) * 104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000) * (104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000 : Int) = (-40990974521241945608737726130681821748450672829371600199573338458222298319794714202111049996352435247238842697796508752022621575081477769895612335173102673735487 : Int) * 104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000 * 743155995019 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2))))) + ((q11EdgeS003G012082P04LogUp - q11EdgeS003G012082P04LogDown) / q11EdgeS003G012082P04LogDown)) = N3.frac (-40990974521241945608737726130681821748450672829371600199573338458222298319794714202111049996352435247238842697796508752022621575081477769895612335173102673735487) (104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G012082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-40990974521241945608737726130681821748450672829371600199573338458222298319794714202111049996352435247238842697796508752022621575081477769895612335173102673735487 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000) * (1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000 : Int) = (1016381837281937943315685580257540553325203076423002178791314075725951754527352874855861457011590261169669746578321258802840692663867324116858136974420908714047140433337 : Int) * 104644784489869581914726991232682913328299087633375934406000418224881334398459558325834157339932932715450808812331927451450054288626287216970569665740800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2))))) + ((q11EdgeS003G012082P04LogUp - q11EdgeS003G012082P04LogDown) / q11EdgeS003G012082P04LogDown)) + ((q11EdgeS003G012082P04LogK : Rat) * L2.hi)) = N3.frac (1016381837281937943315685580257540553325203076423002178791314075725951754527352874855861457011590261169669746578321258802840692663867324116858136974420908714047140433337) (1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1093551120544 : Int) * 1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000 ≤ (1016381835033020260387547225885054445571431373612671789786948581426988158640437728927289860607722554339322552243436046430422936668909419644640097803046592037756914463303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380877184173462792890159845591619834598415093879998224024266625060717810055333561210946700733277845522626320891274290418626447648899637224129474155505873345478947504128 rfl
  have hInt115 : (1016381835033020260387547225885054445571431373612671789786948581426988158640437728927289860607722554339322552243436046430422936668909419644640097803046592037756914463303 : Int) * 1099511627776 < ((1093551120544 : Int)+1) * 1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641044539360419842995845928165049240873255683789688635409331209166638971179623063064777492039504700526697983916654688599440488763466448879098745236494126654521052495871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2))))) + ((q11EdgeS003G012082P04LogK : Rat) * L2.lo))) = N3.frac (1093551120544) 1099511627776 := root129_rdn_cert (1093551120544 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1093551122965 : Int)-1) * 1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000 < (1016381837281937943315685580257540553325203076423002178791314075725951754527352874855861457011590261169669746578321258802840692663867324116858136974420908714047140433337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41448522725131998186314718748517153628812935786995001417819098245637740572637802533890429794913524542054203411646685397988324569337685920543697263074294656430885568511 rfl
  have hInt119 : (1016381837281937943315685580257540553325203076423002178791314075725951754527352874855861457011590261169669746578321258802840692663867324116858136974420908714047140433337 : Int) * 1099511627776 ≤ (1093551122965 : Int) * 1021921723533882635886005773756669075471670777669686859433597834227356781234956624275724192772782546049324304807928979018066936412366086103228219392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 980473200808750637699691055008151921842857841882691858015778735981719040662318821741833762977869021507270101396282293620078611843028400182684522128925705343569114431488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2))))) + ((q11EdgeS003G012082P04LogUp - q11EdgeS003G012082P04LogDown) / q11EdgeS003G012082P04LogDown)) + ((q11EdgeS003G012082P04LogK : Rat) * L2.hi))) = N3.frac (1093551122965) 1099511627776 := root129_rup_cert (1093551122965 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G012082P04LogPositive.lo = N3.frac (34173472517) (34359738368) := rfl
  have hBridge122 : q11EdgeS003G012082P04LogPositive.hi = N3.frac (1093551122965) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1093551120544 : Int) * 34359738368 = (34173472517 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2))))) + ((q11EdgeS003G012082P04LogK : Rat) * L2.lo))) = q11EdgeS003G012082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1093551122965 : Int) * 1099511627776 = (1093551122965 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G012082P04LogY * q11EdgeS003G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082P04LogY) * q11EdgeS003G012082P04LogP6) / ((1 : Rat) - (q11EdgeS003G012082P04LogY ^ 2))))) + ((q11EdgeS003G012082P04LogUp - q11EdgeS003G012082P04LogDown) / q11EdgeS003G012082P04LogDown)) + ((q11EdgeS003G012082P04LogK : Rat) * L2.hi))) = q11EdgeS003G012082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G012082P04LogValue : QI := ⟨((34173472517 : Rat) / 34359738368), ((1093551122965 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G012082P04LogValue_exact : logI q11EdgeS003G012082P04LogArgument = q11EdgeS003G012082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082P04LogArgument q11EdgeS003G012082P04LogK q11EdgeS003G012082P04LogPositive q11EdgeS003G012082P04LogValue q11EdgeS003G012082P04LogK_exact q11EdgeS003G012082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P04LogArgument = N3.frac (69309825255175991346606864971480235250366841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (69309825255175991346606864971480235250366841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69309825255175991346606864971480235250366840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P04LogPositive.lo = N3.frac (34173472517) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G012082P04LogPositive.hi = N3.frac (1093551122965) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G012082P04LogValue.lo = N3.frac (34173472517) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G012082P04LogValue.hi = N3.frac (1093551122965) (1099511627776) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34173472517 : Int) * 34359738368 = (34173472517 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G012082P04LogPositive.lo = q11EdgeS003G012082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1093551122965 : Int) * 1099511627776 = (1093551122965 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G012082P04LogPositive.hi = q11EdgeS003G012082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082P04AtanMagnitude : Rat := ((8225083808185566872971 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082P04AtanReduced : Rat := ((1287564213350000000000 : Rat) / 8225083808185566872971)
def q11EdgeS003G012082P04AtanRatio : Rat := ((-3074826954785566872971 : Rat) / 34187899446092267491884)
def q11EdgeS003G012082P04AtanDown : Rat := ((-98889023455 : Rat) / 1099511627776)
def q11EdgeS003G012082P04AtanUp : Rat := ((-49444511727 : Rat) / 549755813888)
def q11EdgeS003G012082P04AtanIndex : Nat := 1
theorem q11EdgeS003G012082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082P04AtanArgument = q11EdgeS003G012082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082P04AtanArgument = N3.frac (8225083808185566872971) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (8225083808185566872971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8225083808185566872971 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082P04AtanMagnitude = N3.frac (8225083808185566872971) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8225083808185566872971 : Int) * 1287564213350000000000 = (8225083808185566872971 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082P04AtanArgument = q11EdgeS003G012082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082P04AtanMagnitude = q11EdgeS003G012082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G012082P04AtanMagnitude = N3.frac (8225083808185566872971) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (8225083808185566872971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6937519594835566872970 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8225083808185566872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8225083808185566872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (8225083808185566872971 : Int) = (1287564213350000000000 : Int) * 1 * (8225083808185566872971 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082P04AtanMagnitude) = N3.frac (1287564213350000000000) (8225083808185566872971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082P04AtanReduced = N3.frac (1287564213350000000000) (8225083808185566872971) := rfl
  have hInt14 : (8225083808185566872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8225083808185566872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 8225083808185566872971 = (1287564213350000000000 : Int) * 8225083808185566872971 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082P04AtanMagnitude) = q11EdgeS003G012082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082P04AtanIndex_exact : atIdx q11EdgeS003G012082P04AtanReduced = q11EdgeS003G012082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G012082P04AtanReduced = N3.frac (1287564213350000000000) (8225083808185566872971) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8225083808185566872971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8225083808185566872970 rfl
  have hInt12 : (1 : Int) * 8225083808185566872971 ≤ (1287564213350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2075429898614433127029 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8225083808185566872971 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8225083808185566872970 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1287564213350000000000 : Int) * 8 < (3 : Int) * 8225083808185566872971 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14374737717756700618912 rfl
  have hBridge25 : q11EdgeS003G012082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G012082P04AtanIndex]
theorem q11EdgeS003G012082P04AtanRatio_exact : (q11EdgeS003G012082P04AtanReduced - (q11EdgeS003G012082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082P04AtanReduced * ((q11EdgeS003G012082P04AtanIndex : Rat) / 4)) = q11EdgeS003G012082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G012082P04AtanReduced = N3.frac (1287564213350000000000) (8225083808185566872971) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G012082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G012082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8225083808185566872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32900335232742267491884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 4 - (1 : Int) * 8225083808185566872971) * (32900335232742267491884 : Int) = (-3074826954785566872971 : Int) * 8225083808185566872971 * 4 := rfl
  have hBridge16 : (q11EdgeS003G012082P04AtanReduced - ((q11EdgeS003G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3074826954785566872971) (32900335232742267491884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8225083808185566872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8225083808185566872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (1 : Int) * (8225083808185566872971 : Int) = (321891053337500000000 : Int) * 8225083808185566872971 * 4 := rfl
  have hBridge22 : (q11EdgeS003G012082P04AtanReduced * ((q11EdgeS003G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (321891053337500000000) (8225083808185566872971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8225083808185566872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8225083808185566872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8225083808185566872971 + (321891053337500000000 : Int) * 1) * (8225083808185566872971 : Int) = (8546974861523066872971 : Int) * 1 * 8225083808185566872971 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082P04AtanReduced * ((q11EdgeS003G012082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8546974861523066872971) (8225083808185566872971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32900335232742267491884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8225083808185566872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34187899446092267491884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8546974861523066872971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3074826954785566872971 : Int) * 8225083808185566872971 * (34187899446092267491884 : Int) = (-3074826954785566872971 : Int) * 32900335232742267491884 * (8546974861523066872971 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082P04AtanReduced - ((q11EdgeS003G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P04AtanReduced * ((q11EdgeS003G012082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3074826954785566872971) (34187899446092267491884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082P04AtanRatio = N3.frac (-3074826954785566872971) (34187899446092267491884) := rfl
  have hInt35 : (34187899446092267491884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34187899446092267491884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3074826954785566872971 : Int) * 34187899446092267491884 = (-3074826954785566872971 : Int) * 34187899446092267491884 := rfl
  have hBridge38 : ((q11EdgeS003G012082P04AtanReduced - ((q11EdgeS003G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P04AtanReduced * ((q11EdgeS003G012082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082P04AtanDown_exact : rdn q11EdgeS003G012082P04AtanRatio = q11EdgeS003G012082P04AtanDown := by
  have hBridge1 : q11EdgeS003G012082P04AtanRatio = N3.frac (-3074826954785566872971) (34187899446092267491884) := rfl
  have hInt2 : 0 < (34187899446092267491884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-98889023455 : Int) * 34187899446092267491884 ≤ (-3074826954785566872971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15999962567804470896724 rfl
  have hInt4 : (-3074826954785566872971 : Int) * 1099511627776 < ((-98889023455 : Int)+1) * 34187899446092267491884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18187936878287796595159 rfl
  have hBridge5 : (rdn q11EdgeS003G012082P04AtanRatio) = N3.frac (-98889023455) 1099511627776 := root129_rdn_cert (-98889023455 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98889023455 : Int) * 1099511627776 = (-98889023455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082P04AtanRatio) = q11EdgeS003G012082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082P04AtanUp_exact : rup q11EdgeS003G012082P04AtanRatio = q11EdgeS003G012082P04AtanUp := by
  have hBridge1 : q11EdgeS003G012082P04AtanRatio = N3.frac (-3074826954785566872971) (34187899446092267491884) := rfl
  have hInt2 : 0 < (34187899446092267491884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-98889023454 : Int)-1) * 34187899446092267491884 < (-3074826954785566872971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15999962567804470896723 rfl
  have hInt4 : (-3074826954785566872971 : Int) * 1099511627776 ≤ (-98889023454 : Int) * 34187899446092267491884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18187936878287796595160 rfl
  have hBridge5 : (rup q11EdgeS003G012082P04AtanRatio) = N3.frac (-98889023454) 1099511627776 := root129_rup_cert (-98889023454 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P04AtanUp = N3.frac (-49444511727) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98889023454 : Int) * 549755813888 = (-49444511727 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082P04AtanRatio) = q11EdgeS003G012082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082P04AtanH0 : Rat := ((1784697344305527078972183391236176402193306847732654178252214542227343985882302592266419811738339012056838060465929189057793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G012082P04AtanH1 : Rat := ((491032015354375802649742553429204394628023698778613272391257742968233189522167914438293327531331391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G012082P04AtanH2 : Rat := ((1217394650497834761844611705249749251785442964927468577580907082801572789893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G012082P04AtanH3 : Rat := ((143784382543646274706289807043351799459400360331199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G012082P04AtanH4 : Rat := ((13210172665121969060534711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G012082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P04AtanP1 : Rat := ((9779038959883540137025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082P04AtanP2 : Rat := ((95629602978920150525395989887684155775850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082P04AtanP3 : Rat := ((935165613249055200257633161995775392266818106593615881398431890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082P04AtanP4 : Rat := ((9145020965905893727332079915374463773642652999900132080136863291770888520637942312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082P04AtanP5 : Rat := ((89429516314545538564607123820050378192293865156891742935820386191684225418929256809782436872404803236337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082P04AtanP6 : Rat := ((874534724203481487101563040509184953680384153536359394934587596871511501994036396849950246079701271501560469202458002717011962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082P04AtanH6_exact : hsum (-q11EdgeS003G012082P04AtanDown ^ 2) 6 0 = q11EdgeS003G012082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge8 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (-9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082P04AtanH5_exact : hsum (-q11EdgeS003G012082P04AtanDown ^ 2) 5 1 = q11EdgeS003G012082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge8 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (-9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9779038959883540137025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH6)) = q11EdgeS003G012082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P04AtanDown ^ 2) 5 0 q11EdgeS003G012082P04AtanH6 q11EdgeS003G012082P04AtanH5 q11EdgeS003G012082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5092504432f678d4 : q11EdgeS003G012082P04AtanH4 = N3.frac (13210172665121969060534711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanH4_exact : hsum (-q11EdgeS003G012082P04AtanDown ^ 2) 4 2 = q11EdgeS003G012082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge8 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (-9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P04AtanH4 = N3.frac (13210172665121969060534711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5092504432f678d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9779038959883540137025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9779038959883540137025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH5) = N3.frac (-9779038959883540137025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9779038959883540137025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13210172665121969060534711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH5)) = N3.frac (13210172665121969060534711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13210172665121969060534711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13210172665121969060534711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH5)) = q11EdgeS003G012082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P04AtanDown ^ 2) 4 1 q11EdgeS003G012082P04AtanH5 q11EdgeS003G012082P04AtanH4 q11EdgeS003G012082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_70702429a23c4d6c : q11EdgeS003G012082P04AtanH3 = N3.frac (143784382543646274706289807043351799459400360331199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanH3_exact : hsum (-q11EdgeS003G012082P04AtanDown ^ 2) 3 3 = q11EdgeS003G012082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge8 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (-9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P04AtanH3 = N3.frac (143784382543646274706289807043351799459400360331199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70702429a23c4d6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P04AtanH4 = N3.frac (13210172665121969060534711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5092504432f678d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9779038959883540137025 : Int) * (13210172665121969060534711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-129182793159016313696427342222888498076708774775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH4) = N3.frac (-129182793159016313696427342222888498076708774775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-129182793159016313696427342222888498076708774775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143784382543646274706289807043351799459400360331199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH4)) = N3.frac (143784382543646274706289807043351799459400360331199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143784382543646274706289807043351799459400360331199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143784382543646274706289807043351799459400360331199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH4)) = q11EdgeS003G012082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P04AtanDown ^ 2) 3 2 q11EdgeS003G012082P04AtanH4 q11EdgeS003G012082P04AtanH3 q11EdgeS003G012082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb69e3b7aca6b2e5 : q11EdgeS003G012082P04AtanH2 = N3.frac (1217394650497834761844611705249749251785442964927468577580907082801572789893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanH2_exact : hsum (-q11EdgeS003G012082P04AtanDown ^ 2) 2 4 = q11EdgeS003G012082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge8 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (-9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P04AtanH2 = N3.frac (1217394650497834761844611705249749251785442964927468577580907082801572789893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb69e3b7aca6b2e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P04AtanH3 = N3.frac (143784382543646274706289807043351799459400360331199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70702429a23c4d6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9779038959883540137025 : Int) * (143784382543646274706289807043351799459400360331199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1406073078717115711322692553018655936600675121467072079473202938842542975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH3) = N3.frac (-1406073078717115711322692553018655936600675121467072079473202938842542975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1406073078717115711322692553018655936600675121467072079473202938842542975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217394650497834761844611705249749251785442964927468577580907082801572789893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH3)) = N3.frac (1217394650497834761844611705249749251785442964927468577580907082801572789893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217394650497834761844611705249749251785442964927468577580907082801572789893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217394650497834761844611705249749251785442964927468577580907082801572789893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH3)) = q11EdgeS003G012082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P04AtanDown ^ 2) 2 3 q11EdgeS003G012082P04AtanH3 q11EdgeS003G012082P04AtanH2 q11EdgeS003G012082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_30a413c5dd5dcc84 : q11EdgeS003G012082P04AtanH1 = N3.frac (491032015354375802649742553429204394628023698778613272391257742968233189522167914438293327531331391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanH1_exact : hsum (-q11EdgeS003G012082P04AtanDown ^ 2) 1 5 = q11EdgeS003G012082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge8 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (-9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P04AtanH1 = N3.frac (491032015354375802649742553429204394628023698778613272391257742968233189522167914438293327531331391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_30a413c5dd5dcc84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P04AtanH2 = N3.frac (1217394650497834761844611705249749251785442964927468577580907082801572789893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb69e3b7aca6b2e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9779038959883540137025 : Int) * (1217394650497834761844611705249749251785442964927468577580907082801572789893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2380989943354426383507460695962143845201045885773517466508868438699567133160052617010914551017665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH2) = N3.frac (-2380989943354426383507460695962143845201045885773517466508868438699567133160052617010914551017665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2380989943354426383507460695962143845201045885773517466508868438699567133160052617010914551017665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491032015354375802649742553429204394628023698778613272391257742968233189522167914438293327531331391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH2)) = N3.frac (491032015354375802649742553429204394628023698778613272391257742968233189522167914438293327531331391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491032015354375802649742553429204394628023698778613272391257742968233189522167914438293327531331391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491032015354375802649742553429204394628023698778613272391257742968233189522167914438293327531331391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH2)) = q11EdgeS003G012082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P04AtanDown ^ 2) 1 4 q11EdgeS003G012082P04AtanH2 q11EdgeS003G012082P04AtanH1 q11EdgeS003G012082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c99f7a1f7f082ea4 : q11EdgeS003G012082P04AtanH0 = N3.frac (1784697344305527078972183391236176402193306847732654178252214542227343985882302592266419811738339012056838060465929189057793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanH0_exact : hsum (-q11EdgeS003G012082P04AtanDown ^ 2) 0 6 = q11EdgeS003G012082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge8 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (-9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P04AtanH0 = N3.frac (1784697344305527078972183391236176402193306847732654178252214542227343985882302592266419811738339012056838060465929189057793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c99f7a1f7f082ea4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P04AtanH1 = N3.frac (491032015354375802649742553429204394628023698778613272391257742968233189522167914438293327531331391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_30a413c5dd5dcc84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9779038959883540137025 : Int) * (491032015354375802649742553429204394628023698778613272391257742968233189522167914438293327531331391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4801821208700573659368594961910826717179266697997716139432391855324816175368355611924418084796505128242837711184823851775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH1) = N3.frac (-4801821208700573659368594961910826717179266697997716139432391855324816175368355611924418084796505128242837711184823851775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4801821208700573659368594961910826717179266697997716139432391855324816175368355611924418084796505128242837711184823851775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784697344305527078972183391236176402193306847732654178252214542227343985882302592266419811738339012056838060465929189057793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH1)) = N3.frac (1784697344305527078972183391236176402193306847732654178252214542227343985882302592266419811738339012056838060465929189057793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784697344305527078972183391236176402193306847732654178252214542227343985882302592266419811738339012056838060465929189057793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784697344305527078972183391236176402193306847732654178252214542227343985882302592266419811738339012056838060465929189057793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P04AtanDown ^ 2)) * q11EdgeS003G012082P04AtanH1)) = q11EdgeS003G012082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P04AtanDown ^ 2) 0 5 q11EdgeS003G012082P04AtanH1 q11EdgeS003G012082P04AtanH0 q11EdgeS003G012082P04AtanH1_exact hBridge33
theorem q11EdgeS003G012082P04AtanP0_exact : (q11EdgeS003G012082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G012082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ff2ca84e0c907f6f : q11EdgeS003G012082P04AtanP1 = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanP1_exact : (q11EdgeS003G012082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G012082P04AtanP1 = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff2ca84e0c907f6f
  have hBridge2 : q11EdgeS003G012082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge10 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9779038959883540137025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P04AtanP0 * (q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9779038959883540137025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9779038959883540137025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P04AtanP0 * (q11EdgeS003G012082P04AtanDown ^ 2)) = q11EdgeS003G012082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04AtanDown ^ 2) 0 q11EdgeS003G012082P04AtanP0 q11EdgeS003G012082P04AtanP1 q11EdgeS003G012082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6c4e220bfe915dc7 : q11EdgeS003G012082P04AtanP2 = N3.frac (95629602978920150525395989887684155775850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanP2_exact : (q11EdgeS003G012082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G012082P04AtanP2 = N3.frac (95629602978920150525395989887684155775850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c4e220bfe915dc7
  have hBridge2 : q11EdgeS003G012082P04AtanP1 = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff2ca84e0c907f6f
  have hBridge3 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge10 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9779038959883540137025 : Int) * (9779038959883540137025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (95629602978920150525395989887684155775850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P04AtanP1 * (q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (95629602978920150525395989887684155775850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95629602978920150525395989887684155775850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (95629602978920150525395989887684155775850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P04AtanP1 * (q11EdgeS003G012082P04AtanDown ^ 2)) = q11EdgeS003G012082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04AtanDown ^ 2) 1 q11EdgeS003G012082P04AtanP1 q11EdgeS003G012082P04AtanP2 q11EdgeS003G012082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0527c348b0cf6da7 : q11EdgeS003G012082P04AtanP3 = N3.frac (935165613249055200257633161995775392266818106593615881398431890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanP3_exact : (q11EdgeS003G012082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G012082P04AtanP3 = N3.frac (935165613249055200257633161995775392266818106593615881398431890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0527c348b0cf6da7
  have hBridge2 : q11EdgeS003G012082P04AtanP2 = N3.frac (95629602978920150525395989887684155775850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c4e220bfe915dc7
  have hBridge3 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge10 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95629602978920150525395989887684155775850625 : Int) * (9779038959883540137025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (935165613249055200257633161995775392266818106593615881398431890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P04AtanP2 * (q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (935165613249055200257633161995775392266818106593615881398431890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (935165613249055200257633161995775392266818106593615881398431890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (935165613249055200257633161995775392266818106593615881398431890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P04AtanP2 * (q11EdgeS003G012082P04AtanDown ^ 2)) = q11EdgeS003G012082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04AtanDown ^ 2) 2 q11EdgeS003G012082P04AtanP2 q11EdgeS003G012082P04AtanP3 q11EdgeS003G012082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d1ac8821577952f0 : q11EdgeS003G012082P04AtanP4 = N3.frac (9145020965905893727332079915374463773642652999900132080136863291770888520637942312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanP4_exact : (q11EdgeS003G012082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G012082P04AtanP4 = N3.frac (9145020965905893727332079915374463773642652999900132080136863291770888520637942312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1ac8821577952f0
  have hBridge2 : q11EdgeS003G012082P04AtanP3 = N3.frac (935165613249055200257633161995775392266818106593615881398431890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0527c348b0cf6da7
  have hBridge3 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge10 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (935165613249055200257633161995775392266818106593615881398431890625 : Int) * (9779038959883540137025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9145020965905893727332079915374463773642652999900132080136863291770888520637942312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P04AtanP3 * (q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (9145020965905893727332079915374463773642652999900132080136863291770888520637942312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9145020965905893727332079915374463773642652999900132080136863291770888520637942312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9145020965905893727332079915374463773642652999900132080136863291770888520637942312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P04AtanP3 * (q11EdgeS003G012082P04AtanDown ^ 2)) = q11EdgeS003G012082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04AtanDown ^ 2) 3 q11EdgeS003G012082P04AtanP3 q11EdgeS003G012082P04AtanP4 q11EdgeS003G012082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_278d238d99c335ed : q11EdgeS003G012082P04AtanP5 = N3.frac (89429516314545538564607123820050378192293865156891742935820386191684225418929256809782436872404803236337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanP5_exact : (q11EdgeS003G012082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G012082P04AtanP5 = N3.frac (89429516314545538564607123820050378192293865156891742935820386191684225418929256809782436872404803236337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_278d238d99c335ed
  have hBridge2 : q11EdgeS003G012082P04AtanP4 = N3.frac (9145020965905893727332079915374463773642652999900132080136863291770888520637942312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d1ac8821577952f0
  have hBridge3 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge10 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9145020965905893727332079915374463773642652999900132080136863291770888520637942312890625 : Int) * (9779038959883540137025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (89429516314545538564607123820050378192293865156891742935820386191684225418929256809782436872404803236337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P04AtanP4 * (q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (89429516314545538564607123820050378192293865156891742935820386191684225418929256809782436872404803236337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89429516314545538564607123820050378192293865156891742935820386191684225418929256809782436872404803236337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (89429516314545538564607123820050378192293865156891742935820386191684225418929256809782436872404803236337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P04AtanP4 * (q11EdgeS003G012082P04AtanDown ^ 2)) = q11EdgeS003G012082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04AtanDown ^ 2) 4 q11EdgeS003G012082P04AtanP4 q11EdgeS003G012082P04AtanP5 q11EdgeS003G012082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_199e4f6ad6722dda : q11EdgeS003G012082P04AtanP6 = N3.frac (874534724203481487101563040509184953680384153536359394934587596871511501994036396849950246079701271501560469202458002717011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanP6_exact : (q11EdgeS003G012082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G012082P04AtanP6 = N3.frac (874534724203481487101563040509184953680384153536359394934587596871511501994036396849950246079701271501560469202458002717011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_199e4f6ad6722dda
  have hBridge2 : q11EdgeS003G012082P04AtanP5 = N3.frac (89429516314545538564607123820050378192293865156891742935820386191684225418929256809782436872404803236337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_278d238d99c335ed
  have hBridge3 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98889023455 : Int) * (-98889023455 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9779038959883540137025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P04AtanDown ^ 2) = (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanDown) := pow_two q11EdgeS003G012082P04AtanDown
  have hBridge10 : (q11EdgeS003G012082P04AtanDown ^ 2) = N3.frac (9779038959883540137025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89429516314545538564607123820050378192293865156891742935820386191684225418929256809782436872404803236337890625 : Int) * (9779038959883540137025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (874534724203481487101563040509184953680384153536359394934587596871511501994036396849950246079701271501560469202458002717011962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P04AtanP5 * (q11EdgeS003G012082P04AtanDown ^ 2)) = N3.frac (874534724203481487101563040509184953680384153536359394934587596871511501994036396849950246079701271501560469202458002717011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (874534724203481487101563040509184953680384153536359394934587596871511501994036396849950246079701271501560469202458002717011962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (874534724203481487101563040509184953680384153536359394934587596871511501994036396849950246079701271501560469202458002717011962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P04AtanP5 * (q11EdgeS003G012082P04AtanDown ^ 2)) = q11EdgeS003G012082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P04AtanDown ^ 2) 5 q11EdgeS003G012082P04AtanP5 q11EdgeS003G012082P04AtanP6 q11EdgeS003G012082P04AtanP5_exact hBridge19
def q11EdgeS003G012082P04AtanSeries : QI := ⟨((-2773675631677524621541658655489639407600509958336189381727858867696147870947452087936988617223485166691881880980577325950659862643208856123248879463939116023595 : Rat) / (9009 * 2 ^ 520)), ((-2773675631649280924959454279005881284537295940653946239480964542829611945385281032268000149857119078282034661991638486293264135510583736931434203346773439234261 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G012082P04AtanShifted : QI := ⟨((2289615840426131499482278068871241938540986457878545965795898535173210830014664732821779107395408502981025577932872027128788386980675666019810380532818070158167337580122034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2289615840439599143527177693983715801182075879141843720913922725830600930491600013131833421963735248864690357019775543775739199130653812688183063155277064085856641655780191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G012082P04AtanPositive : QI := ⟨((20871757138020897786445790933881682655747356934790082836973859600842016223693101639476772525736152102621986468978077550634490016329078282718920708823337880057628278076365820377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20871757138034365430564415498960497373655818421000180193997683111981411250891174349624772013734003131168009698719391243660871673822319401086598487106351577750361173914655698471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G012082P04AtanValue : QI := ⟨((194546951105 : Rat) / 137438953472), ((778187804421 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_f0b6ff412f20e781 : q11EdgeS003G012082P04AtanSeries.lo = N3.frac (-2773675631677524621541658655489639407600509958336189381727858867696147870947452087936988617223485166691881880980577325950659862643208856123248879463939116023595) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db0bcbe0cdaab600 : q11EdgeS003G012082P04AtanSeries.hi = N3.frac (-2773675631649280924959454279005881284537295940653946239480964542829611945385281032268000149857119078282034661991638486293264135510583736931434203346773439234261) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanSeries_exact : atser q11EdgeS003G012082P04AtanRatio = q11EdgeS003G012082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082P04AtanRatio q11EdgeS003G012082P04AtanDown q11EdgeS003G012082P04AtanUp q11EdgeS003G012082P04AtanH0 q11EdgeS003G012082P04AtanP6 q11EdgeS003G012082P04AtanSeries
    q11EdgeS003G012082P04AtanDown_exact q11EdgeS003G012082P04AtanUp_exact q11EdgeS003G012082P04AtanH0_exact q11EdgeS003G012082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P04AtanDown = N3.frac (-98889023455) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P04AtanUp = N3.frac (-49444511727) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082P04AtanH0 = N3.frac (1784697344305527078972183391236176402193306847732654178252214542227343985882302592266419811738339012056838060465929189057793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c99f7a1f7f082ea4
  have hBridge7 : q11EdgeS003G012082P04AtanP6 = N3.frac (874534724203481487101563040509184953680384153536359394934587596871511501994036396849950246079701271501560469202458002717011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_199e4f6ad6722dda
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-98889023455 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98889023454 rfl
  have hBridge11 : q11EdgeS003G012082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-98889023455 : Int) * (1784697344305527078972183391236176402193306847732654178252214542227343985882302592266419811738339012056838060465929189057793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-176486977541105477998617880668515689681011434309446552602586994772011907362268209916041290371869290886030186754551979805105221327534815 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanH0) = N3.frac (-176486977541105477998617880668515689681011434309446552602586994772011907362268209916041290371869290886030186754551979805105221327534815) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G012082P04AtanDown) = N3.frac (98889023455) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-98889023455) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (98889023455 : Int) * (874534724203481487101563040509184953680384153536359394934587596871511501994036396849950246079701271501560469202458002717011962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (86481884853970036970644747480073906027432597132467365400996041057778985541990544518218418000158600836911136308062674574335049725806605224609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G012082P04AtanDown) * q11EdgeS003G012082P04AtanP6) = N3.frac (86481884853970036970644747480073906027432597132467365400996041057778985541990544518218418000158600836911136308062674574335049725806605224609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (86481884853970036970644747480073906027432597132467365400996041057778985541990544518218418000158600836911136308062674574335049725806605224609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (86481884853970036970644747480073906027432597132467365400996041057778985541990544518218418000158600836911136308062674574335049725806605224609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G012082P04AtanDown) * q11EdgeS003G012082P04AtanP6) / (13 : Rat)) = N3.frac (86481884853970036970644747480073906027432597132467365400996041057778985541990544518218418000158600836911136308062674574335049725806605224609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-176486977541105477998617880668515689681011434309446552602586994772011907362268209916041290371869290886030186754551979805105221327534815 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (86481884853970036970644747480073906027432597132467365400996041057778985541990544518218418000158600836911136308062674574335049725806605224609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2773675631677524621541658655489639407600509958336189381727858867696147870947452087936988617223485166691881880980577325950659862643208856123248879463939116023595 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanH0) - (((-q11EdgeS003G012082P04AtanDown) * q11EdgeS003G012082P04AtanP6) / (13 : Rat))) = N3.frac (-2773675631677524621541658655489639407600509958336189381727858867696147870947452087936988617223485166691881880980577325950659862643208856123248879463939116023595) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-176486977541105477998617880668515689681011434309446552602586994772011907362268209916041290371869290886030186754551979805105221327534815 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (86481884853970036970644747480073906027432597132467365400996041057778985541990544518218418000158600836911136308062674574335049725806605224609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2773675631677404757649251053018398093980502575902435360148233267927702090434546006263027418328782915964533661159817367115736887776248827744328911509097807429845 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanH0) + (((-q11EdgeS003G012082P04AtanDown) * q11EdgeS003G012082P04AtanP6) / (13 : Rat))) = N3.frac (-2773675631677404757649251053018398093980502575902435360148233267927702090434546006263027418328782915964533661159817367115736887776248827744328911509097807429845) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-49444511727 : Int) * 1099511627776 - (-98889023455 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G012082P04AtanUp - q11EdgeS003G012082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2773675631677404757649251053018398093980502575902435360148233267927702090434546006263027418328782915964533661159817367115736887776248827744328911509097807429845 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2773675631649280924959454279005881284537295940653946239480964542829611945385281032268000149857119078282034661991638486293264135510583736931434203346773439234261 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanH0) + (((-q11EdgeS003G012082P04AtanDown) * q11EdgeS003G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P04AtanUp - q11EdgeS003G012082P04AtanDown)) = N3.frac (-2773675631649280924959454279005881284537295940653946239480964542829611945385281032268000149857119078282034661991638486293264135510583736931434203346773439234261) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G012082P04AtanSeries.lo = N3.frac (-2773675631677524621541658655489639407600509958336189381727858867696147870947452087936988617223485166691881880980577325950659862643208856123248879463939116023595) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0b6ff412f20e781
  have hBridge53 : q11EdgeS003G012082P04AtanSeries.hi = N3.frac (-2773675631649280924959454279005881284537295940653946239480964542829611945385281032268000149857119078282034661991638486293264135510583736931434203346773439234261) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db0bcbe0cdaab600
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2773675631677524621541658655489639407600509958336189381727858867696147870947452087936988617223485166691881880980577325950659862643208856123248879463939116023595 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2773675631677524621541658655489639407600509958336189381727858867696147870947452087936988617223485166691881880980577325950659862643208856123248879463939116023595 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanH0) - (((-q11EdgeS003G012082P04AtanDown) * q11EdgeS003G012082P04AtanP6) / (13 : Rat))) = q11EdgeS003G012082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2773675631649280924959454279005881284537295940653946239480964542829611945385281032268000149857119078282034661991638486293264135510583736931434203346773439234261 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2773675631649280924959454279005881284537295940653946239480964542829611945385281032268000149857119078282034661991638486293264135510583736931434203346773439234261 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G012082P04AtanDown * q11EdgeS003G012082P04AtanH0) + (((-q11EdgeS003G012082P04AtanDown) * q11EdgeS003G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P04AtanUp - q11EdgeS003G012082P04AtanDown)) = q11EdgeS003G012082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_daa7698ede9202d4 : q11EdgeS003G012082P04AtanShifted.lo = N3.frac (2289615840426131499482278068871241938540986457878545965795898535173210830014664732821779107395408502981025577932872027128788386980675666019810380532818070158167337580122034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a037762df6555c0b : q11EdgeS003G012082P04AtanShifted.hi = N3.frac (2289615840439599143527177693983715801182075879141843720913922725830600930491600013131833421963735248864690357019775543775739199130653812688183063155277064085856641655780191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanShifted_exact : atanS q11EdgeS003G012082P04AtanReduced = q11EdgeS003G012082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082P04AtanReduced q11EdgeS003G012082P04AtanRatio q11EdgeS003G012082P04AtanIndex q11EdgeS003G012082P04AtanSeries q11EdgeS003G012082P04AtanShifted
    q11EdgeS003G012082P04AtanIndex_exact q11EdgeS003G012082P04AtanRatio_exact q11EdgeS003G012082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G012082P04AtanSeries.lo = N3.frac (-2773675631677524621541658655489639407600509958336189381727858867696147870947452087936988617223485166691881880980577325950659862643208856123248879463939116023595) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0b6ff412f20e781
  have hBridge9 : q11EdgeS003G012082P04AtanSeries.hi = N3.frac (-2773675631649280924959454279005881284537295940653946239480964542829611945385281032268000149857119078282034661991638486293264135510583736931434203346773439234261) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db0bcbe0cdaab600
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2773675631677524621541658655489639407600509958336189381727858867696147870947452087936988617223485166691881880980577325950659862643208856123248879463939116023595 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2289615840426131499482278068871241938540986457878545965795898535173210830014664732821779107395408502981025577932872027128788386980675666019810380532818070158167337580122034649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G012082P04AtanSeries.lo) = N3.frac (2289615840426131499482278068871241938540986457878545965795898535173210830014664732821779107395408502981025577932872027128788386980675666019810380532818070158167337580122034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2773675631649280924959454279005881284537295940653946239480964542829611945385281032268000149857119078282034661991638486293264135510583736931434203346773439234261 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2289615840439599143527177693983715801182075879141843720913922725830600930491600013131833421963735248864690357019775543775739199130653812688183063155277064085856641655780191783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G012082P04AtanSeries.hi) = N3.frac (2289615840439599143527177693983715801182075879141843720913922725830600930491600013131833421963735248864690357019775543775739199130653812688183063155277064085856641655780191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G012082P04AtanShifted.lo = N3.frac (2289615840426131499482278068871241938540986457878545965795898535173210830014664732821779107395408502981025577932872027128788386980675666019810380532818070158167337580122034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daa7698ede9202d4
  have hBridge21 : q11EdgeS003G012082P04AtanShifted.hi = N3.frac (2289615840439599143527177693983715801182075879141843720913922725830600930491600013131833421963735248864690357019775543775739199130653812688183063155277064085856641655780191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a037762df6555c0b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2289615840426131499482278068871241938540986457878545965795898535173210830014664732821779107395408502981025577932872027128788386980675666019810380532818070158167337580122034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2289615840426131499482278068871241938540986457878545965795898535173210830014664732821779107395408502981025577932872027128788386980675666019810380532818070158167337580122034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G012082P04AtanSeries.lo) = q11EdgeS003G012082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2289615840439599143527177693983715801182075879141843720913922725830600930491600013131833421963735248864690357019775543775739199130653812688183063155277064085856641655780191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2289615840439599143527177693983715801182075879141843720913922725830600930491600013131833421963735248864690357019775543775739199130653812688183063155277064085856641655780191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G012082P04AtanSeries.hi) = q11EdgeS003G012082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G012082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5e2002e1a99ceaec : q11EdgeS003G012082P04AtanPositive.lo = N3.frac (20871757138020897786445790933881682655747356934790082836973859600842016223693101639476772525736152102621986468978077550634490016329078282718920708823337880057628278076365820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ebc55ddc6f2a7e1 : q11EdgeS003G012082P04AtanPositive.hi = N3.frac (20871757138034365430564415498960497373655818421000180193997683111981411250891174349624772013734003131168009698719391243660871673822319401086598487106351577750361173914655698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P04AtanPositive_exact : atanP q11EdgeS003G012082P04AtanMagnitude = q11EdgeS003G012082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082P04AtanMagnitude q11EdgeS003G012082P04AtanReduced q11EdgeS003G012082P04AtanShifted q11EdgeS003G012082P04AtanPositive
    q11EdgeS003G012082P04AtanReduced_exact q11EdgeS003G012082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P04AtanMagnitude = N3.frac (8225083808185566872971) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (8225083808185566872971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6937519594835566872970 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082P04AtanShifted.lo = N3.frac (2289615840426131499482278068871241938540986457878545965795898535173210830014664732821779107395408502981025577932872027128788386980675666019810380532818070158167337580122034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daa7698ede9202d4
  have hBridge24 : q11EdgeS003G012082P04AtanShifted.hi = N3.frac (2289615840439599143527177693983715801182075879141843720913922725830600930491600013131833421963735248864690357019775543775739199130653812688183063155277064085856641655780191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a037762df6555c0b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2289615840439599143527177693983715801182075879141843720913922725830600930491600013131833421963735248864690357019775543775739199130653812688183063155277064085856641655780191783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20871757138020897786445790933881682655747356934790082836973859600842016223693101639476772525736152102621986468978077550634490016329078282718920708823337880057628278076365820377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P04AtanShifted.hi) = N3.frac (20871757138020897786445790933881682655747356934790082836973859600842016223693101639476772525736152102621986468978077550634490016329078282718920708823337880057628278076365820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2289615840426131499482278068871241938540986457878545965795898535173210830014664732821779107395408502981025577932872027128788386980675666019810380532818070158167337580122034649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20871757138034365430564415498960497373655818421000180193997683111981411250891174349624772013734003131168009698719391243660871673822319401086598487106351577750361173914655698471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P04AtanShifted.lo) = N3.frac (20871757138034365430564415498960497373655818421000180193997683111981411250891174349624772013734003131168009698719391243660871673822319401086598487106351577750361173914655698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082P04AtanPositive.lo = N3.frac (20871757138020897786445790933881682655747356934790082836973859600842016223693101639476772525736152102621986468978077550634490016329078282718920708823337880057628278076365820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e2002e1a99ceaec
  have hBridge46 : q11EdgeS003G012082P04AtanPositive.hi = N3.frac (20871757138034365430564415498960497373655818421000180193997683111981411250891174349624772013734003131168009698719391243660871673822319401086598487106351577750361173914655698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ebc55ddc6f2a7e1
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20871757138020897786445790933881682655747356934790082836973859600842016223693101639476772525736152102621986468978077550634490016329078282718920708823337880057628278076365820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20871757138020897786445790933881682655747356934790082836973859600842016223693101639476772525736152102621986468978077550634490016329078282718920708823337880057628278076365820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P04AtanShifted.hi) = q11EdgeS003G012082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20871757138034365430564415498960497373655818421000180193997683111981411250891174349624772013734003131168009698719391243660871673822319401086598487106351577750361173914655698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20871757138034365430564415498960497373655818421000180193997683111981411250891174349624772013734003131168009698719391243660871673822319401086598487106351577750361173914655698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P04AtanShifted.lo) = q11EdgeS003G012082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082P04AtanValue_exact : atanI q11EdgeS003G012082P04AtanArgument = q11EdgeS003G012082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082P04AtanArgument q11EdgeS003G012082P04AtanMagnitude q11EdgeS003G012082P04AtanPositive q11EdgeS003G012082P04AtanValue
    q11EdgeS003G012082P04AtanMagnitude_exact q11EdgeS003G012082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P04AtanArgument = N3.frac (8225083808185566872971) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (8225083808185566872971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8225083808185566872971 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P04AtanPositive.lo = N3.frac (20871757138020897786445790933881682655747356934790082836973859600842016223693101639476772525736152102621986468978077550634490016329078282718920708823337880057628278076365820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e2002e1a99ceaec
  have hBridge10 : q11EdgeS003G012082P04AtanPositive.hi = N3.frac (20871757138034365430564415498960497373655818421000180193997683111981411250891174349624772013734003131168009698719391243660871673822319401086598487106351577750361173914655698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ebc55ddc6f2a7e1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1556375608840 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20871757138020897786445790933881682655747356934790082836973859600842016223693101639476772525736152102621986468978077550634490016329078282718920708823337880057628278076365820377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9464879535423105619381561889034716772985847045037955414150512143553469844842503199684512318931585353375300810559646739551873824899151890953264156406059433672957197164899991552 rfl
  have hInt13 : (20871757138020897786445790933881682655747356934790082836973859600842016223693101639476772525736152102621986468978077550634490016329078282718920708823337880057628278076365820377 : Int) * 1099511627776 < ((1556375608840 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5280108457845065434092851100325203608174017051363029930076973824035564841062353332787177811950449922510868258092947600309145307211788862055454196120284758327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G012082P04AtanPositive.lo) = N3.frac (1556375608840) 1099511627776 := root129_rdn_cert (1556375608840 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1556375608842 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20871757138034365430564415498960497373655818421000180193997683111981411250891174349624772013734003131168009698719391243660871673822319401086598487106351577750361173914655698471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9527722849331702953934765119913543258494305097336585614138920970397153063768397585744581774643393941869765757981928341513304467288297202964158964921237030813317128443444330495 rfl
  have hInt17 : (20871757138034365430564415498960497373655818421000180193997683111981411250891174349624772013734003131168009698719391243660871673822319401086598487106351577750361173914655698471 : Int) * 1099511627776 ≤ (1556375608842 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5217265143936468099539647869446377122665558999064399730088564997191881622136458946727108356238641334016403310670665998347714664822643550044559387605107161186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G012082P04AtanPositive.hi) = N3.frac (1556375608842) 1099511627776 := root129_rup_cert (1556375608842 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082P04AtanValue.lo = N3.frac (194546951105) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G012082P04AtanValue.hi = N3.frac (778187804421) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1556375608840 : Int) * 137438953472 = (194546951105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082P04AtanPositive.lo) = q11EdgeS003G012082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1556375608842 : Int) * 549755813888 = (778187804421 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082P04AtanPositive.hi) = q11EdgeS003G012082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082P04 : EV := ⟨⟨((-502123914827 : Rat) / 1099511627776), ((-125530978215 : Rat) / 274877906944)⟩, ⟨((34173472517 : Rat) / 68719476736), ((1093551122965 : Rat) / 2199023255552)⟩, ⟨((194546951105 : Rat) / 137438953472), ((778187804421 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G012082P04AtU_exact : edge q11EdgeS003G012082P04U q11EdgeS003G012082Y = q11EdgeS003G012082P04 := by
  refine q11Edge082_exact q11EdgeS003G012082P04U q11EdgeS003G012082Y q11EdgeS003G012082P04LogArgument q11EdgeS003G012082P04AtanArgument q11EdgeS003G012082P04LogValue q11EdgeS003G012082P04AtanValue q11EdgeS003G012082P04
    q11EdgeS003G012082P04LogArgument_exact q11EdgeS003G012082P04AtanArgument_exact q11EdgeS003G012082P04LogValue_exact q11EdgeS003G012082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P04U = N3.frac (8225083808185566872971) (5063226162868732645000) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (5063226162868732645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063226162868732644999 rfl
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (8225083808185566872971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8225083808185566872971 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082P04LogValue.lo = N3.frac (34173472517) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G012082P04LogValue.hi = N3.frac (1093551122965) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (34173472517 : Int) * (68719476736 : Int) = (34173472517 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.lo) = N3.frac (34173472517) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1093551122965 : Int) * (2199023255552 : Int) = (1093551122965 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.hi) = N3.frac (1093551122965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082P04AtanValue.lo = N3.frac (194546951105) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G012082P04AtanValue.hi = N3.frac (778187804421) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((34173472517 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-34546004219 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.lo) - (1 : Rat)) = N3.frac (-34546004219) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347942252508364420019881246720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8225083808185566872971 : Int) * (-34546004219 : Int) * (347942252508364420019881246720000 : Int) = (-284143779939207179928562803064649 : Int) * 5063226162868732645000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.lo) - (1 : Rat))) = N3.frac (-284143779939207179928562803064649) (347942252508364420019881246720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1087319539088638812562128896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (194546951105 : Int) * (1087319539088638812562128896 : Int) = (391393268842422247268359375 : Int) * 1012645232573746529 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082P04AtanValue.lo) = N3.frac (391393268842422247268359375) (1087319539088638812562128896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347942252508364420019881246720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1087319539088638812562128896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347942252508364420019881246720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-284143779939207179928562803064649 : Int) * 1087319539088638812562128896 + (391393268842422247268359375 : Int) * 347942252508364420019881246720000) * (347942252508364420019881246720000 : Int) = (-158897933909632060802687803064649 : Int) * 347942252508364420019881246720000 * 1087319539088638812562128896 := rfl
  have hBridge57 : ((q11EdgeS003G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P04AtanValue.lo)) = N3.frac (-158897933909632060802687803064649) (347942252508364420019881246720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1093551122965 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1105472132587 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1105472132587) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8225083808185566872971 : Int) * (-1105472132587 : Int) * (11134152080267661440636199895040000 : Int) = (-9092600938141701858096752298605977 : Int) * 5063226162868732645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9092600938141701858096752298605977) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (778187804421 : Int) * (4349278156354555250248515584 : Int) = (1565573075371700808156796875 : Int) * 1012645232573746529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082P04AtanValue.hi) = N3.frac (1565573075371700808156796875) (4349278156354555250248515584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11134152080267661440636199895040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9092600938141701858096752298605977 : Int) * 4349278156354555250248515584 + (1565573075371700808156796875 : Int) * 11134152080267661440636199895040000) * (11134152080267661440636199895040000 : Int) = (-5084733865190147789215352298605977 : Int) * 11134152080267661440636199895040000 * 4349278156354555250248515584 := rfl
  have hBridge77 : ((q11EdgeS003G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P04AtanValue.hi)) = N3.frac (-5084733865190147789215352298605977) (11134152080267661440636199895040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347942252508364420019881246720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-502123914827 : Int) * 347942252508364420019881246720000 ≤ (-158897933909632060802687803064649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1688284739433271134309765349376 rfl
  have hInt80 : (-158897933909632060802687803064649 : Int) * 1099511627776 < ((-502123914827 : Int)+1) * 347942252508364420019881246720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346253967768931148885571481370623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P04AtanValue.lo))) = N3.frac (-502123914827) 1099511627776 := root129_rdn_cert (-502123914827 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11134152080267661440636199895040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-502123912860 : Int)-1) * 11134152080267661440636199895040000 < (-5084733865190147789215352298605977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10469571296081216849681319196622847 rfl
  have hInt84 : (-5084733865190147789215352298605977 : Int) * 1099511627776 ≤ (-502123912860 : Int) * 11134152080267661440636199895040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 664580784186444590954880698417152 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P04AtanValue.hi))) = N3.frac (-502123912860) 1099511627776 := root129_rup_cert (-502123912860 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082P04.g.lo = N3.frac (-502123914827) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-502123914827 : Int) * 1099511627776 = (-502123914827 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P04AtanValue.lo))) = q11EdgeS003G012082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082P04.g.hi = N3.frac (-125530978215) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-502123912860 : Int) * 274877906944 = (-125530978215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P04AtanValue.hi))) = q11EdgeS003G012082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082P04.l.lo = N3.frac (34173472517) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (34173472517 : Int) * 68719476736 = (34173472517 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.lo) = q11EdgeS003G012082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082P04.l.hi = N3.frac (1093551122965) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1093551122965 : Int) * 2199023255552 = (1093551122965 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P04LogValue.hi) = q11EdgeS003G012082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082P04.a.lo = N3.frac (194546951105) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (194546951105 : Int) * 137438953472 = (194546951105 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G012082P04AtanValue.lo = q11EdgeS003G012082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082P04.a.hi = N3.frac (778187804421) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (778187804421 : Int) * 549755813888 = (778187804421 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G012082P04AtanValue.hi = q11EdgeS003G012082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082P04_exact : edge (q11EdgeS003G012082X - pinnedEdge 4) q11EdgeS003G012082Y = q11EdgeS003G012082P04 := by
  rw [q11EdgeS003G012082P04U_exact]
  exact q11EdgeS003G012082P04AtU_exact

end Li2Lean.P0.Q11Data
end
