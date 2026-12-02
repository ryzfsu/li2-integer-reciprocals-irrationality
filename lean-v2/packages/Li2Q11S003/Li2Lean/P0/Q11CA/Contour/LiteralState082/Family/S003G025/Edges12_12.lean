/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G025.Coordinates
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
def q11EdgeS003G025082F03U : Rat := ((29948829065857805653461 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082F03LogArgument : Rat := ((900195084525147362429846559827039653221278521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082F03AtanArgument : Rat := ((29948829065857805653461 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082F03U_exact : q11EdgeS003G025082X + frequencyEdge 3 = q11EdgeS003G025082F03U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 2 + (7 : Int) * 5124434015719686445000) * (5124434015719686445000 : Int) = (29948829065857805653461 : Int) * 5124434015719686445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G025082X + frequencyEdge 3) = N3.frac (29948829065857805653461) (5124434015719686445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082F03U = N3.frac (29948829065857805653461) (5124434015719686445000) := rfl
  have hInt9 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29948829065857805653461 : Int) * 5124434015719686445000 = (29948829065857805653461 : Int) * 5124434015719686445000 := rfl
  have hBridge12 : (q11EdgeS003G025082X + frequencyEdge 3) = q11EdgeS003G025082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082F03LogArgument_exact : q11EdgeS003G025082F03U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082F03LogArgument := by
  have hBridge1 : q11EdgeS003G025082F03U = N3.frac (29948829065857805653461) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29948829065857805653461 : Int) * (29948829065857805653461 : Int) * (26259823981464991623302801929116738025000000 : Int) = (896932362415969323998724059827039653221278521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082F03U * q11EdgeS003G025082F03U) = N3.frac (896932362415969323998724059827039653221278521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03U ^ 2) = (q11EdgeS003G025082F03U * q11EdgeS003G025082F03U) := pow_two q11EdgeS003G025082F03U
  have hBridge8 : (q11EdgeS003G025082F03U ^ 2) = N3.frac (896932362415969323998724059827039653221278521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((896932362415969323998724059827039653221278521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (900195084525147362429846559827039653221278521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082F03U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (900195084525147362429846559827039653221278521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082F03LogArgument = N3.frac (900195084525147362429846559827039653221278521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (900195084525147362429846559827039653221278521 : Int) * 26259823981464991623302801929116738025000000 = (900195084525147362429846559827039653221278521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082F03U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082F03AtanArgument_exact : q11EdgeS003G025082F03U / q11EdgeS003G025082Y = q11EdgeS003G025082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G025082F03U = N3.frac (29948829065857805653461) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29948829065857805653461 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (29948829065857805653461 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082F03U / q11EdgeS003G025082Y) = N3.frac (29948829065857805653461) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082F03AtanArgument = N3.frac (29948829065857805653461) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29948829065857805653461 : Int) * 1806300669650000000000 = (29948829065857805653461 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082F03U / q11EdgeS003G025082Y) = q11EdgeS003G025082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082F03LogK : Int := 5
def q11EdgeS003G025082F03LogDown : Rat := ((1177862715541 : Rat) / 1099511627776)
def q11EdgeS003G025082F03LogUp : Rat := ((588931357771 : Rat) / 549755813888)
def q11EdgeS003G025082F03LogY : Rat := ((78351087765 : Rat) / 2277374343317)
theorem q11EdgeS003G025082F03LogK_exact : logRed q11EdgeS003G025082F03LogArgument = q11EdgeS003G025082F03LogK := by
  have hBridge1 : q11EdgeS003G025082F03LogArgument = N3.frac (900195084525147362429846559827039653221278521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-263481361137473225776855070368661059136119 : Int) * 900195084525147362429846559827039653221278521 + (9032224523948102054617917071253193774523078 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082F03LogArgument.num = (900195084525147362429846559827039653221278521 : Int) ∧ q11EdgeS003G025082F03LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (-263481361137473225776855070368661059136119) (9032224523948102054617917071253193774523078) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 900195084525147362429846559827039653221278521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (900195084525147362429846559827039653221278521 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 900195084525147362429846559827039653221278521 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26259823981464991623302801929116738025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26259823981464991623302801929116738025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26259823981464991623302801929116738025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (840314367406879731945689661731735616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (900195084525147362429846559827039653221278521 : Int) * 1 * (840314367406879731945689661731735616800000000 : Int) = (900195084525147362429846559827039653221278521 : Int) * 26259823981464991623302801929116738025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082F03LogArgument / pow2z (5 : Int)) = N3.frac (900195084525147362429846559827039653221278521) (840314367406879731945689661731735616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (840314367406879731945689661731735616800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840314367406879731945689661731735616799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (900195084525147362429846559827039653221278521 : Int) * 3 ≤ (4 : Int) * 840314367406879731945689661731735616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 660672216052076840493218967445823507536164437 rfl
  have hBridge42 : (q11EdgeS003G025082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (840314367406879731945689661731735616800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840314367406879731945689661731735616799999999 rfl
  have hInt45 : (2 : Int) * 840314367406879731945689661731735616800000000 ≤ (900195084525147362429846559827039653221278521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1019956518761682623398160356017647726063835563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G025082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G025082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 900195084525147362429846559827039653221278521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G025082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G025082F03LogDown_exact : rdn (q11EdgeS003G025082F03LogArgument / pow2z q11EdgeS003G025082F03LogK) = q11EdgeS003G025082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G025082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F03LogArgument = N3.frac (900195084525147362429846559827039653221278521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840314367406879731945689661731735616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (900195084525147362429846559827039653221278521 : Int) * 1 * (840314367406879731945689661731735616800000000 : Int) = (900195084525147362429846559827039653221278521 : Int) * 26259823981464991623302801929116738025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F03LogArgument / pow2z q11EdgeS003G025082F03LogK) = N3.frac (900195084525147362429846559827039653221278521) (840314367406879731945689661731735616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (840314367406879731945689661731735616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1177862715541 : Int) * 840314367406879731945689661731735616800000000 ≤ (900195084525147362429846559827039653221278521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213740956369425103950315869509927855775799296 rfl
  have hInt18 : (900195084525147362429846559827039653221278521 : Int) * 1099511627776 < ((1177862715541 : Int)+1) * 840314367406879731945689661731735616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626573411037454627995373792221807761024200703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082F03LogArgument / pow2z q11EdgeS003G025082F03LogK)) = N3.frac (1177862715541) 1099511627776 := root129_rdn_cert (1177862715541 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082F03LogDown = N3.frac (1177862715541) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1177862715541 : Int) * 1099511627776 = (1177862715541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082F03LogArgument / pow2z q11EdgeS003G025082F03LogK)) = q11EdgeS003G025082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082F03LogUp_exact : rup (q11EdgeS003G025082F03LogArgument / pow2z q11EdgeS003G025082F03LogK) = q11EdgeS003G025082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G025082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G025082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F03LogArgument = N3.frac (900195084525147362429846559827039653221278521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840314367406879731945689661731735616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (900195084525147362429846559827039653221278521 : Int) * 1 * (840314367406879731945689661731735616800000000 : Int) = (900195084525147362429846559827039653221278521 : Int) * 26259823981464991623302801929116738025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F03LogArgument / pow2z q11EdgeS003G025082F03LogK) = N3.frac (900195084525147362429846559827039653221278521) (840314367406879731945689661731735616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (840314367406879731945689661731735616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1177862715542 : Int)-1) * 840314367406879731945689661731735616800000000 < (900195084525147362429846559827039653221278521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213740956369425103950315869509927855775799295 rfl
  have hInt18 : (900195084525147362429846559827039653221278521 : Int) * 1099511627776 ≤ (1177862715542 : Int) * 840314367406879731945689661731735616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 626573411037454627995373792221807761024200704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082F03LogArgument / pow2z q11EdgeS003G025082F03LogK)) = N3.frac (1177862715542) 1099511627776 := root129_rup_cert (1177862715542 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082F03LogUp = N3.frac (588931357771) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1177862715542 : Int) * 549755813888 = (588931357771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082F03LogArgument / pow2z q11EdgeS003G025082F03LogK)) = q11EdgeS003G025082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082F03LogY_exact : logCoordinate q11EdgeS003G025082F03LogDown = q11EdgeS003G025082F03LogY := by
  have hBridge1 : q11EdgeS003G025082F03LogDown = N3.frac (1177862715541) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1177862715541 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (78351087765 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082F03LogDown - (1 : Rat)) = N3.frac (78351087765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1177862715541 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2277374343317 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082F03LogDown + (1 : Rat)) = N3.frac (2277374343317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78351087765 : Int) * 1099511627776 * (2277374343317 : Int) = (78351087765 : Int) * 1099511627776 * (2277374343317 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082F03LogDown - (1 : Rat)) / (q11EdgeS003G025082F03LogDown + (1 : Rat))) = N3.frac (78351087765) (2277374343317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082F03LogDown = ((q11EdgeS003G025082F03LogDown - (1 : Rat)) / (q11EdgeS003G025082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082F03LogDown = N3.frac (78351087765) (2277374343317) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt23 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78351087765 : Int) * 2277374343317 = (78351087765 : Int) * 2277374343317 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082F03LogDown = q11EdgeS003G025082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082F03LogH0 : Rat := ((289072247730728527706989394648394568161030500275205300223694240139342424088947154783179374444174543384494514338177730192684348 : Rat) / 288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573)
def q11EdgeS003G025082F03LogH1 : Rat := ((55753828597438084571845948748327443817562057461347632821061145136987997008638094184056305419005708237 : Rat) / 167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071)
def q11EdgeS003G025082F03LogH2 : Rat := ((10751390312896394620256985478261800204701054624990088274085289761405219969888 : Rat) / 53711498782630258466708537544069192327281346829744179673715586788322240425065)
def q11EdgeS003G025082F03LogH3 : Rat := ((296162726358692460195524852169906582333058574337031 : Rat) / 2071230437807676313914343766654965807116464820384317)
def q11EdgeS003G025082F03LogH4 : Rat := ((57106022932169535402444404 : Rat) / 513456956060255161273686411)
def q11EdgeS003G025082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082F03LogP1 : Rat := ((6138892953958732695225 : Rat) / 5186433899598536982562489)
def q11EdgeS003G025082F03LogP2 : Rat := ((37686006700164174982974066879743392737800625 : Rat) / 26899096594904887193692776190324231261252789875121)
def q11EdgeS003G025082F03LogP3 : Rat := ((231350360994479444521954202081222657752291422407392909944939515625 : Rat) / 139510386448390281731710487127452447603328173583751116035624900748888936169)
def q11EdgeS003G025082F03LogP4 : Rat := ((1420235101004819089016693094137549721144817535649282725787441572998613458789762250390625 : Rat) / 723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641)
def q11EdgeS003G025082F03LogP5 : Rat := ((8718671254523352950843957245891272960982173153098826093335035796412651710673601654001897538719590215322265625 : Rat) / 3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449)
def q11EdgeS003G025082F03LogP6 : Rat := ((53522989532275955994497630686701807853130914911372778747195045619847026544714124037744702063072994150450535591950094439609619140625 : Rat) / 19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561)
theorem q11EdgeS003G025082F03LogH6_exact : hsum (q11EdgeS003G025082F03LogY ^ 2) 6 0 = q11EdgeS003G025082F03LogH6 := by
  have hBridge1 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt2 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge6 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge8 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082F03LogH5_exact : hsum (q11EdgeS003G025082F03LogY ^ 2) 5 1 = q11EdgeS003G025082F03LogH5 := by
  have hBridge1 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt2 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge6 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge8 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6138892953958732695225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5186433899598536982562489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH6)) = q11EdgeS003G025082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 5 0 q11EdgeS003G025082F03LogH6 q11EdgeS003G025082F03LogH5 q11EdgeS003G025082F03LogH6_exact hBridge32
theorem q11EdgeS003G025082F03LogH4_exact : hsum (q11EdgeS003G025082F03LogY ^ 2) 4 2 = q11EdgeS003G025082F03LogH4 := by
  have hBridge1 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt2 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge6 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge8 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F03LogH4 = N3.frac (57106022932169535402444404) (513456956060255161273686411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57050772895583906808187379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6138892953958732695225 : Int) * (1 : Int) * (57050772895583906808187379 : Int) = (6138892953958732695225 : Int) * 5186433899598536982562489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH5) = N3.frac (6138892953958732695225) (57050772895583906808187379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57050772895583906808187379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (513456956060255161273686411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57050772895583906808187379 + (6138892953958732695225 : Int) * 9) * (513456956060255161273686411 : Int) = (57106022932169535402444404 : Int) * 9 * 57050772895583906808187379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH5)) = N3.frac (57106022932169535402444404) (513456956060255161273686411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (513456956060255161273686411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (513456956060255161273686411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57106022932169535402444404 : Int) * 513456956060255161273686411 = (57106022932169535402444404 : Int) * 513456956060255161273686411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH5)) = q11EdgeS003G025082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 4 1 q11EdgeS003G025082F03LogH5 q11EdgeS003G025082F03LogH4 q11EdgeS003G025082F03LogH5_exact hBridge32
theorem q11EdgeS003G025082F03LogH3_exact : hsum (q11EdgeS003G025082F03LogY ^ 2) 3 3 = q11EdgeS003G025082F03LogH3 := by
  have hBridge1 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt2 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge6 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge8 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F03LogH3 = N3.frac (296162726358692460195524852169906582333058574337031) (2071230437807676313914343766654965807116464820384317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F03LogH4 = N3.frac (57106022932169535402444404) (513456956060255161273686411) := rfl
  have hInt19 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (513456956060255161273686411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295890062543953759130620538093566543873780688626331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6138892953958732695225 : Int) * (57106022932169535402444404 : Int) * (295890062543953759130620538093566543873780688626331 : Int) = (38951973534100152129187725191434065611126530100 : Int) * 5186433899598536982562489 * 513456956060255161273686411 := rfl
  have hBridge23 : ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH4) = N3.frac (38951973534100152129187725191434065611126530100) (295890062543953759130620538093566543873780688626331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295890062543953759130620538093566543873780688626331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2071230437807676313914343766654965807116464820384317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295890062543953759130620538093566543873780688626331 + (38951973534100152129187725191434065611126530100 : Int) * 7) * (2071230437807676313914343766654965807116464820384317 : Int) = (296162726358692460195524852169906582333058574337031 : Int) * 7 * 295890062543953759130620538093566543873780688626331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH4)) = N3.frac (296162726358692460195524852169906582333058574337031) (2071230437807676313914343766654965807116464820384317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2071230437807676313914343766654965807116464820384317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2071230437807676313914343766654965807116464820384317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (296162726358692460195524852169906582333058574337031 : Int) * 2071230437807676313914343766654965807116464820384317 = (296162726358692460195524852169906582333058574337031 : Int) * 2071230437807676313914343766654965807116464820384317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH4)) = q11EdgeS003G025082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 3 2 q11EdgeS003G025082F03LogH4 q11EdgeS003G025082F03LogH3 q11EdgeS003G025082F03LogH4_exact hBridge32
theorem q11EdgeS003G025082F03LogH2_exact : hsum (q11EdgeS003G025082F03LogY ^ 2) 2 4 = q11EdgeS003G025082F03LogH2 := by
  have hBridge1 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt2 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge6 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge8 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F03LogH2 = N3.frac (10751390312896394620256985478261800204701054624990088274085289761405219969888) (53711498782630258466708537544069192327281346829744179673715586788322240425065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F03LogH3 = N3.frac (296162726358692460195524852169906582333058574337031) (2071230437807676313914343766654965807116464820384317) := rfl
  have hInt19 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2071230437807676313914343766654965807116464820384317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10742299756526051693341707508813838465456269365948835934743117357664448085013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6138892953958732695225 : Int) * (296162726358692460195524852169906582333058574337031 : Int) * (10742299756526051693341707508813838465456269365948835934743117357664448085013 : Int) = (1818111274068585383055593889592347848957051808250467868434480748154376975 : Int) * 5186433899598536982562489 * 2071230437807676313914343766654965807116464820384317 := rfl
  have hBridge23 : ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH3) = N3.frac (1818111274068585383055593889592347848957051808250467868434480748154376975) (10742299756526051693341707508813838465456269365948835934743117357664448085013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10742299756526051693341707508813838465456269365948835934743117357664448085013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53711498782630258466708537544069192327281346829744179673715586788322240425065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10742299756526051693341707508813838465456269365948835934743117357664448085013 + (1818111274068585383055593889592347848957051808250467868434480748154376975 : Int) * 5) * (53711498782630258466708537544069192327281346829744179673715586788322240425065 : Int) = (10751390312896394620256985478261800204701054624990088274085289761405219969888 : Int) * 5 * 10742299756526051693341707508813838465456269365948835934743117357664448085013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH3)) = N3.frac (10751390312896394620256985478261800204701054624990088274085289761405219969888) (53711498782630258466708537544069192327281346829744179673715586788322240425065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53711498782630258466708537544069192327281346829744179673715586788322240425065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53711498782630258466708537544069192327281346829744179673715586788322240425065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10751390312896394620256985478261800204701054624990088274085289761405219969888 : Int) * 53711498782630258466708537544069192327281346829744179673715586788322240425065 = (10751390312896394620256985478261800204701054624990088274085289761405219969888 : Int) * 53711498782630258466708537544069192327281346829744179673715586788322240425065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH3)) = q11EdgeS003G025082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 2 3 q11EdgeS003G025082F03LogH3 q11EdgeS003G025082F03LogH2 q11EdgeS003G025082F03LogH3_exact hBridge32
theorem q11EdgeS003G025082F03LogH1_exact : hsum (q11EdgeS003G025082F03LogY ^ 2) 1 5 = q11EdgeS003G025082F03LogH1 := by
  have hBridge1 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt2 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge6 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge8 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F03LogH1 = N3.frac (55753828597438084571845948748327443817562057461347632821061145136987997008638094184056305419005708237) (167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F03LogH2 = N3.frac (10751390312896394620256985478261800204701054624990088274085289761405219969888) (53711498782630258466708537544069192327281346829744179673715586788322240425065) := rfl
  have hInt19 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53711498782630258466708537544069192327281346829744179673715586788322240425065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55714227616895824661026647646912250495540792931507172895411157046903690199863071720581678189656877357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6138892953958732695225 : Int) * (10751390312896394620256985478261800204701054624990088274085289761405219969888 : Int) * (55714227616895824661026647646912250495540792931507172895411157046903690199863071720581678189656877357 : Int) = (13200326847419970273100367138397774007088176613486641883329363361435602925007487824875743116276960 : Int) * 5186433899598536982562489 * 53711498782630258466708537544069192327281346829744179673715586788322240425065 := rfl
  have hBridge23 : ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH2) = N3.frac (13200326847419970273100367138397774007088176613486641883329363361435602925007487824875743116276960) (55714227616895824661026647646912250495540792931507172895411157046903690199863071720581678189656877357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55714227616895824661026647646912250495540792931507172895411157046903690199863071720581678189656877357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55714227616895824661026647646912250495540792931507172895411157046903690199863071720581678189656877357 + (13200326847419970273100367138397774007088176613486641883329363361435602925007487824875743116276960 : Int) * 3) * (167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071 : Int) = (55753828597438084571845948748327443817562057461347632821061145136987997008638094184056305419005708237 : Int) * 3 * 55714227616895824661026647646912250495540792931507172895411157046903690199863071720581678189656877357 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH2)) = N3.frac (55753828597438084571845948748327443817562057461347632821061145136987997008638094184056305419005708237) (167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55753828597438084571845948748327443817562057461347632821061145136987997008638094184056305419005708237 : Int) * 167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071 = (55753828597438084571845948748327443817562057461347632821061145136987997008638094184056305419005708237 : Int) * 167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH2)) = q11EdgeS003G025082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 1 4 q11EdgeS003G025082F03LogH2 q11EdgeS003G025082F03LogH1 q11EdgeS003G025082F03LogH2_exact hBridge32
theorem q11EdgeS003G025082F03LogH0_exact : hsum (q11EdgeS003G025082F03LogY ^ 2) 0 6 = q11EdgeS003G025082F03LogH0 := by
  have hBridge1 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt2 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge6 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge8 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F03LogH0 = N3.frac (289072247730728527706989394648394568161030500275205300223694240139342424088947154783179374444174543384494514338177730192684348) (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F03LogH1 = N3.frac (55753828597438084571845948748327443817562057461347632821061145136987997008638094184056305419005708237) (167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071) := rfl
  have hInt19 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6138892953958732695225 : Int) * (55753828597438084571845948748327443817562057461347632821061145136987997008638094184056305419005708237 : Int) * (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 : Int) = (114088928511011849864085871108111290661705439203898029182352637046258485434540960241473125311879184493470823152906331022775 : Int) * 5186433899598536982562489 * 167142682850687473983079942940736751486622378794521518686233471140711070599589215161745034568970632071 := rfl
  have hBridge23 : ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH1) = N3.frac (114088928511011849864085871108111290661705439203898029182352637046258485434540960241473125311879184493470823152906331022775) (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 + (114088928511011849864085871108111290661705439203898029182352637046258485434540960241473125311879184493470823152906331022775 : Int) * 1) * (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 : Int) = (289072247730728527706989394648394568161030500275205300223694240139342424088947154783179374444174543384494514338177730192684348 : Int) * 1 * 288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH1)) = N3.frac (289072247730728527706989394648394568161030500275205300223694240139342424088947154783179374444174543384494514338177730192684348) (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (289072247730728527706989394648394568161030500275205300223694240139342424088947154783179374444174543384494514338177730192684348 : Int) * 288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 = (289072247730728527706989394648394568161030500275205300223694240139342424088947154783179374444174543384494514338177730192684348 : Int) * 288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082F03LogY ^ 2) * q11EdgeS003G025082F03LogH1)) = q11EdgeS003G025082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 0 5 q11EdgeS003G025082F03LogH1 q11EdgeS003G025082F03LogH0 q11EdgeS003G025082F03LogH1_exact hBridge32
theorem q11EdgeS003G025082F03LogP0_exact : (q11EdgeS003G025082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082F03LogP0 := by
  have hBridge1 : q11EdgeS003G025082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082F03LogP1_exact : (q11EdgeS003G025082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082F03LogP1 := by
  have hBridge1 : q11EdgeS003G025082F03LogP1 = N3.frac (6138892953958732695225) (5186433899598536982562489) := rfl
  have hBridge2 : q11EdgeS003G025082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt4 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge8 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge10 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6138892953958732695225 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 1 * 5186433899598536982562489 := rfl
  have hBridge15 : (q11EdgeS003G025082F03LogP0 * (q11EdgeS003G025082F03LogY ^ 2)) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6138892953958732695225 : Int) * 5186433899598536982562489 = (6138892953958732695225 : Int) * 5186433899598536982562489 := rfl
  have hBridge19 : (q11EdgeS003G025082F03LogP0 * (q11EdgeS003G025082F03LogY ^ 2)) = q11EdgeS003G025082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 0 q11EdgeS003G025082F03LogP0 q11EdgeS003G025082F03LogP1 q11EdgeS003G025082F03LogP0_exact hBridge19
theorem q11EdgeS003G025082F03LogP2_exact : (q11EdgeS003G025082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082F03LogP2 := by
  have hBridge1 : q11EdgeS003G025082F03LogP2 = N3.frac (37686006700164174982974066879743392737800625) (26899096594904887193692776190324231261252789875121) := rfl
  have hBridge2 : q11EdgeS003G025082F03LogP1 = N3.frac (6138892953958732695225) (5186433899598536982562489) := rfl
  have hBridge3 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt4 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge8 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge10 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge9.trans hBridge8
  have hInt11 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26899096594904887193692776190324231261252789875121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6138892953958732695225 : Int) * (6138892953958732695225 : Int) * (26899096594904887193692776190324231261252789875121 : Int) = (37686006700164174982974066879743392737800625 : Int) * 5186433899598536982562489 * 5186433899598536982562489 := rfl
  have hBridge15 : (q11EdgeS003G025082F03LogP1 * (q11EdgeS003G025082F03LogY ^ 2)) = N3.frac (37686006700164174982974066879743392737800625) (26899096594904887193692776190324231261252789875121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26899096594904887193692776190324231261252789875121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26899096594904887193692776190324231261252789875121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37686006700164174982974066879743392737800625 : Int) * 26899096594904887193692776190324231261252789875121 = (37686006700164174982974066879743392737800625 : Int) * 26899096594904887193692776190324231261252789875121 := rfl
  have hBridge19 : (q11EdgeS003G025082F03LogP1 * (q11EdgeS003G025082F03LogY ^ 2)) = q11EdgeS003G025082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 1 q11EdgeS003G025082F03LogP1 q11EdgeS003G025082F03LogP2 q11EdgeS003G025082F03LogP1_exact hBridge19
theorem q11EdgeS003G025082F03LogP3_exact : (q11EdgeS003G025082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082F03LogP3 := by
  have hBridge1 : q11EdgeS003G025082F03LogP3 = N3.frac (231350360994479444521954202081222657752291422407392909944939515625) (139510386448390281731710487127452447603328173583751116035624900748888936169) := rfl
  have hBridge2 : q11EdgeS003G025082F03LogP2 = N3.frac (37686006700164174982974066879743392737800625) (26899096594904887193692776190324231261252789875121) := rfl
  have hBridge3 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt4 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge8 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge10 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge9.trans hBridge8
  have hInt11 : (26899096594904887193692776190324231261252789875121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139510386448390281731710487127452447603328173583751116035624900748888936169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37686006700164174982974066879743392737800625 : Int) * (6138892953958732695225 : Int) * (139510386448390281731710487127452447603328173583751116035624900748888936169 : Int) = (231350360994479444521954202081222657752291422407392909944939515625 : Int) * 26899096594904887193692776190324231261252789875121 * 5186433899598536982562489 := rfl
  have hBridge15 : (q11EdgeS003G025082F03LogP2 * (q11EdgeS003G025082F03LogY ^ 2)) = N3.frac (231350360994479444521954202081222657752291422407392909944939515625) (139510386448390281731710487127452447603328173583751116035624900748888936169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139510386448390281731710487127452447603328173583751116035624900748888936169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139510386448390281731710487127452447603328173583751116035624900748888936169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231350360994479444521954202081222657752291422407392909944939515625 : Int) * 139510386448390281731710487127452447603328173583751116035624900748888936169 = (231350360994479444521954202081222657752291422407392909944939515625 : Int) * 139510386448390281731710487127452447603328173583751116035624900748888936169 := rfl
  have hBridge19 : (q11EdgeS003G025082F03LogP2 * (q11EdgeS003G025082F03LogY ^ 2)) = q11EdgeS003G025082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 2 q11EdgeS003G025082F03LogP2 q11EdgeS003G025082F03LogP3 q11EdgeS003G025082F03LogP2_exact hBridge19
theorem q11EdgeS003G025082F03LogP4_exact : (q11EdgeS003G025082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082F03LogP4 := by
  have hBridge1 : q11EdgeS003G025082F03LogP4 = N3.frac (1420235101004819089016693094137549721144817535649282725787441572998613458789762250390625) (723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641) := rfl
  have hBridge2 : q11EdgeS003G025082F03LogP3 = N3.frac (231350360994479444521954202081222657752291422407392909944939515625) (139510386448390281731710487127452447603328173583751116035624900748888936169) := rfl
  have hBridge3 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt4 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge8 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge10 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge9.trans hBridge8
  have hInt11 : (139510386448390281731710487127452447603328173583751116035624900748888936169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231350360994479444521954202081222657752291422407392909944939515625 : Int) * (6138892953958732695225 : Int) * (723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641 : Int) = (1420235101004819089016693094137549721144817535649282725787441572998613458789762250390625 : Int) * 139510386448390281731710487127452447603328173583751116035624900748888936169 * 5186433899598536982562489 := rfl
  have hBridge15 : (q11EdgeS003G025082F03LogP3 * (q11EdgeS003G025082F03LogY ^ 2)) = N3.frac (1420235101004819089016693094137549721144817535649282725787441572998613458789762250390625) (723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1420235101004819089016693094137549721144817535649282725787441572998613458789762250390625 : Int) * 723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641 = (1420235101004819089016693094137549721144817535649282725787441572998613458789762250390625 : Int) * 723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641 := rfl
  have hBridge19 : (q11EdgeS003G025082F03LogP3 * (q11EdgeS003G025082F03LogY ^ 2)) = q11EdgeS003G025082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 3 q11EdgeS003G025082F03LogP3 q11EdgeS003G025082F03LogP4 q11EdgeS003G025082F03LogP3_exact hBridge19
theorem q11EdgeS003G025082F03LogP5_exact : (q11EdgeS003G025082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082F03LogP5 := by
  have hBridge1 : q11EdgeS003G025082F03LogP5 = N3.frac (8718671254523352950843957245891272960982173153098826093335035796412651710673601654001897538719590215322265625) (3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449) := rfl
  have hBridge2 : q11EdgeS003G025082F03LogP4 = N3.frac (1420235101004819089016693094137549721144817535649282725787441572998613458789762250390625) (723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641) := rfl
  have hBridge3 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt4 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge8 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge10 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge9.trans hBridge8
  have hInt11 : (723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1420235101004819089016693094137549721144817535649282725787441572998613458789762250390625 : Int) * (6138892953958732695225 : Int) * (3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449 : Int) = (8718671254523352950843957245891272960982173153098826093335035796412651710673601654001897538719590215322265625 : Int) * 723561397622023696896449969440418837604425882227365881758586455154593379219000931436125690774764641 * 5186433899598536982562489 := rfl
  have hBridge15 : (q11EdgeS003G025082F03LogP4 * (q11EdgeS003G025082F03LogY ^ 2)) = N3.frac (8718671254523352950843957245891272960982173153098826093335035796412651710673601654001897538719590215322265625) (3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8718671254523352950843957245891272960982173153098826093335035796412651710673601654001897538719590215322265625 : Int) * 3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449 = (8718671254523352950843957245891272960982173153098826093335035796412651710673601654001897538719590215322265625 : Int) * 3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449 := rfl
  have hBridge19 : (q11EdgeS003G025082F03LogP4 * (q11EdgeS003G025082F03LogY ^ 2)) = q11EdgeS003G025082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 4 q11EdgeS003G025082F03LogP4 q11EdgeS003G025082F03LogP5 q11EdgeS003G025082F03LogP4_exact hBridge19
theorem q11EdgeS003G025082F03LogP6_exact : (q11EdgeS003G025082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082F03LogP6 := by
  have hBridge1 : q11EdgeS003G025082F03LogP6 = N3.frac (53522989532275955994497630686701807853130914911372778747195045619847026544714124037744702063072994150450535591950094439609619140625) (19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561) := rfl
  have hBridge2 : q11EdgeS003G025082F03LogP5 = N3.frac (8718671254523352950843957245891272960982173153098826093335035796412651710673601654001897538719590215322265625) (3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449) := rfl
  have hBridge3 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hInt4 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge8 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge10 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge9.trans hBridge8
  have hInt11 : (3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8718671254523352950843957245891272960982173153098826093335035796412651710673601654001897538719590215322265625 : Int) * (6138892953958732695225 : Int) * (19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561 : Int) = (53522989532275955994497630686701807853130914911372778747195045619847026544714124037744702063072994150450535591950094439609619140625 : Int) * 3752703361067759946196432581523200738576218114753264963565089448081768384461202776921271445699515119480533032662660050151449 * 5186433899598536982562489 := rfl
  have hBridge15 : (q11EdgeS003G025082F03LogP5 * (q11EdgeS003G025082F03LogY ^ 2)) = N3.frac (53522989532275955994497630686701807853130914911372778747195045619847026544714124037744702063072994150450535591950094439609619140625) (19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53522989532275955994497630686701807853130914911372778747195045619847026544714124037744702063072994150450535591950094439609619140625 : Int) * 19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561 = (53522989532275955994497630686701807853130914911372778747195045619847026544714124037744702063072994150450535591950094439609619140625 : Int) * 19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561 := rfl
  have hBridge19 : (q11EdgeS003G025082F03LogP5 * (q11EdgeS003G025082F03LogY ^ 2)) = q11EdgeS003G025082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03LogY ^ 2) 5 q11EdgeS003G025082F03LogP5 q11EdgeS003G025082F03LogP6 q11EdgeS003G025082F03LogP5_exact hBridge19
def q11EdgeS003G025082F03LogPositive : QI := ⟨((3886302281465 : Rat) / 1099511627776), ((3886302281467 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082F03LogPositive_exact : logPos q11EdgeS003G025082F03LogArgument q11EdgeS003G025082F03LogK = q11EdgeS003G025082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082F03LogArgument q11EdgeS003G025082F03LogK q11EdgeS003G025082F03LogDown q11EdgeS003G025082F03LogUp q11EdgeS003G025082F03LogY q11EdgeS003G025082F03LogH0 q11EdgeS003G025082F03LogP6 q11EdgeS003G025082F03LogPositive
    q11EdgeS003G025082F03LogDown_exact q11EdgeS003G025082F03LogUp_exact q11EdgeS003G025082F03LogY_exact q11EdgeS003G025082F03LogH0_exact q11EdgeS003G025082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F03LogDown = N3.frac (1177862715541) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082F03LogUp = N3.frac (588931357771) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G025082F03LogY = N3.frac (78351087765) (2277374343317) := rfl
  have hBridge7 : q11EdgeS003G025082F03LogH0 = N3.frac (289072247730728527706989394648394568161030500275205300223694240139342424088947154783179374444174543384494514338177730192684348) (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573) := rfl
  have hBridge8 : q11EdgeS003G025082F03LogP6 = N3.frac (53522989532275955994497630686701807853130914911372778747195045619847026544714124037744702063072994150450535591950094439609619140625) (19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1177862715541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177862715540 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2277374343317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2277374343316 rfl
  have hInt15 : (0 : Int) * 2277374343317 ≤ (78351087765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78351087765 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G025082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78351087765 : Int) * (289072247730728527706989394648394568161030500275205300223694240139342424088947154783179374444174543384494514338177730192684348 : Int) * (658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641 : Int) = (22649125052376132961759560264020584126334175379904467131219841541682604099180948690863926712813317741697329833071614228495501711089802220 : Int) * 2277374343317 * 288958158802217515857125308777286456870368794836001402194511887502296165603512613822937901318862664200001043515024823861661573 := rfl
  have hBridge21 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0) = N3.frac (22649125052376132961759560264020584126334175379904467131219841541682604099180948690863926712813317741697329833071614228495501711089802220) (658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (22649125052376132961759560264020584126334175379904467131219841541682604099180948690863926712813317741697329833071614228495501711089802220 : Int) * (658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641 : Int) = (45298250104752265923519120528041168252668350759808934262439683083365208198361897381727853425626635483394659666143228456991003422179604440 : Int) * 1 * 658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0)) = N3.frac (45298250104752265923519120528041168252668350759808934262439683083365208198361897381727853425626635483394659666143228456991003422179604440) (658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (44324873729085882659818791338621742425244388825142079509482292979249922012118290525722372761344866906040569406671219898297931223519053822554788698979243212132837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78351087765 : Int) * (53522989532275955994497630686701807853130914911372778747195045619847026544714124037744702063072994150450535591950094439609619140625 : Int) * (44324873729085882659818791338621742425244388825142079509482292979249922012118290525722372761344866906040569406671219898297931223519053822554788698979243212132837 : Int) = (4193584450288529728324161719018330565484826544255715784253405766933813202679181029316431324007608730283281528456138076937891761625333251953125 : Int) * 2277374343317 * 19463147926979198767133201750240547726420985324970189655582127043586521927941717869157906903152377535036305503888216524781216693088654916336556396561 := rfl
  have hBridge31 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) = N3.frac (4193584450288529728324161719018330565484826544255715784253405766933813202679181029316431324007608730283281528456138076937891761625333251953125) (44324873729085882659818791338621742425244388825142079509482292979249922012118290525722372761344866906040569406671219898297931223519053822554788698979243212132837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2277374343317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (78351087765 : Int) * (78351087765 : Int) * (5186433899598536982562489 : Int) = (6138892953958732695225 : Int) * 2277374343317 * 2277374343317 := rfl
  have hBridge36 : (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) = N3.frac (6138892953958732695225) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G025082F03LogY ^ 2) = (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogY) := pow_two q11EdgeS003G025082F03LogY
  have hBridge38 : (q11EdgeS003G025082F03LogY ^ 2) = N3.frac (6138892953958732695225) (5186433899598536982562489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5186433899598536982562489 - (6138892953958732695225 : Int) * 1) * (5186433899598536982562489 : Int) = (5180295006644578249867264 : Int) * 1 * 5186433899598536982562489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2)) = N3.frac (5180295006644578249867264) (5186433899598536982562489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (44324873729085882659818791338621742425244388825142079509482292979249922012118290525722372761344866906040569406671219898297931223519053822554788698979243212132837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5186433899598536982562489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (44272408844680114262259344803249468309640124782684630937112772672503952075107550705155358384463541458329565387734830962451888138494847888396210335971543626022912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5180295006644578249867264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4193584450288529728324161719018330565484826544255715784253405766933813202679181029316431324007608730283281528456138076937891761625333251953125 : Int) * 5186433899598536982562489 * (44272408844680114262259344803249468309640124782684630937112772672503952075107550705155358384463541458329565387734830962451888138494847888396210335971543626022912 : Int) = (4193584450288529728324161719018330565484826544255715784253405766933813202679181029316431324007608730283281528456138076937891761625333251953125 : Int) * 44324873729085882659818791338621742425244388825142079509482292979249922012118290525722372761344866906040569406671219898297931223519053822554788698979243212132837 * (5180295006644578249867264 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2))) = N3.frac (4193584450288529728324161719018330565484826544255715784253405766933813202679181029316431324007608730283281528456138076937891761625333251953125) (44272408844680114262259344803249468309640124782684630937112772672503952075107550705155358384463541458329565387734830962451888138494847888396210335971543626022912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44272408844680114262259344803249468309640124782684630937112772672503952075107550705155358384463541458329565387734830962451888138494847888396210335971543626022912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22136204422340057131129672401624734154820062391342315468556386336251976037553775352577679192231770729164782693867415481225944069247423944198105167985771813011456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (4193584450288529728324161719018330565484826544255715784253405766933813202679181029316431324007608730283281528456138076937891761625333251953125 : Int) * (22136204422340057131129672401624734154820062391342315468556386336251976037553775352577679192231770729164782693867415481225944069247423944198105167985771813011456 : Int) = (4193584450288529728324161719018330565484826544255715784253405766933813202679181029316431324007608730283281528456138076937891761625333251953125 : Int) * 1 * 44272408844680114262259344803249468309640124782684630937112772672503952075107550705155358384463541458329565387734830962451888138494847888396210335971543626022912 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2)))) = N3.frac (4193584450288529728324161719018330565484826544255715784253405766933813202679181029316431324007608730283281528456138076937891761625333251953125) (22136204422340057131129672401624734154820062391342315468556386336251976037553775352577679192231770729164782693867415481225944069247423944198105167985771813011456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G025082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G025082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G025082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G025082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((588931357771 : Int) * 1099511627776 - (1177862715541 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G025082F03LogUp - q11EdgeS003G025082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1177862715541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1177862715541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1177862715541 : Int) = (1 : Int) * 1099511627776 * (1177862715541 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G025082F03LogUp - q11EdgeS003G025082F03LogDown) / q11EdgeS003G025082F03LogDown) = N3.frac (1) (1177862715541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22136204422340057131129672401624734154820062391342315468556386336251976037553775352577679192231770729164782693867415481225944069247423944198105167985771813011456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((45298250104752265923519120528041168252668350759808934262439683083365208198361897381727853425626635483394659666143228456991003422179604440 : Int) * 22136204422340057131129672401624734154820062391342315468556386336251976037553775352577679192231770729164782693867415481225944069247423944198105167985771813011456 - (4193584450288529728324161719018330565484826544255715784253405766933813202679181029316431324007608730283281528456138076937891761625333251953125 : Int) * 658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641) * (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 : Int) = (117329149413692703079774448199551180240831158532161035721596461406196825941635431258537120972427865313483610499695052946133269167656462173148739067539838612135455 : Int) * 658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641 * 22136204422340057131129672401624734154820062391342315468556386336251976037553775352577679192231770729164782693867415481225944069247423944198105167985771813011456 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2))))) = N3.frac (117329149413692703079774448199551180240831158532161035721596461406196825941635431258537120972427865313483610499695052946133269167656462173148739067539838612135455) (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G025082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((117329149413692703079774448199551180240831158532161035721596461406196825941635431258537120972427865313483610499695052946133269167656462173148739067539838612135455 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112) * (162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000 : Int) = (574553824197433474155942103752345327069954459224169546364094150699567846471032777525867219028424293356503004108923193276603646905828856358667286862074304708677998153206793465327 : Int) * 1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2))))) + ((q11EdgeS003G025082F03LogK : Rat) * L2.lo)) = N3.frac (574553824197433474155942103752345327069954459224169546364094150699567846471032777525867219028424293356503004108923193276603646905828856358667286862074304708677998153206793465327) (162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22136204422340057131129672401624734154820062391342315468556386336251976037553775352577679192231770729164782693867415481225944069247423944198105167985771813011456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((45298250104752265923519120528041168252668350759808934262439683083365208198361897381727853425626635483394659666143228456991003422179604440 : Int) * 22136204422340057131129672401624734154820062391342315468556386336251976037553775352577679192231770729164782693867415481225944069247423944198105167985771813011456 + (4193584450288529728324161719018330565484826544255715784253405766933813202679181029316431324007608730283281528456138076937891761625333251953125 : Int) * 658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641) * (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 : Int) = (117329149413692703725586453543984758402752063260983942806259749221577056716659919366344354185021743828214034396866797409758624549901726021584070357841159412916705 : Int) * 658065897148289518458515784472053600920353777135247394032817712501891909470946621893539419927715008107786461625744399664905116863368257641 * 22136204422340057131129672401624734154820062391342315468556386336251976037553775352577679192231770729164782693867415481225944069247423944198105167985771813011456 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2))))) = N3.frac (117329149413692703725586453543984758402752063260983942806259749221577056716659919366344354185021743828214034396866797409758624549901726021584070357841159412916705) (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1177862715541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((117329149413692703725586453543984758402752063260983942806259749221577056716659919366344354185021743828214034396866797409758624549901726021584070357841159412916705 : Int) * 1177862715541 + (1 : Int) * 1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112) * (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 : Int) = (117329149415139805937101232753773642179779777740042863752715280806212027661133599284068364887457291682179523878508432069923299718268277489550137438531129132589537 : Int) * 1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 * 1177862715541 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2))))) + ((q11EdgeS003G025082F03LogUp - q11EdgeS003G025082F03LogDown) / q11EdgeS003G025082F03LogDown)) = N3.frac (117329149415139805937101232753773642179779777740042863752715280806212027661133599284068364887457291682179523878508432069923299718268277489550137438531129132589537) (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G025082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((117329149415139805937101232753773642179779777740042863752715280806212027661133599284068364887457291682179523878508432069923299718268277489550137438531129132589537 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112) * (162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000 : Int) = (574553824197571480639577932081128685065410539001172581974362223154085401056956199077093668488405031984836889289188868902835648390485263741315124199344235427955413666214388732433 : Int) * 1704487740520184399096984774925104529921144804133358291078841747891402154891640702148481297801846346145688267427790992054397693332051643703254097934904429601882112 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2))))) + ((q11EdgeS003G025082F03LogUp - q11EdgeS003G025082F03LogDown) / q11EdgeS003G025082F03LogDown)) + ((q11EdgeS003G025082F03LogK : Rat) * L2.hi)) = N3.frac (574553824197571480639577932081128685065410539001172581974362223154085401056956199077093668488405031984836889289188868902835648390485263741315124199344235427955413666214388732433) (162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3886302281465 : Int) * 162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000 ≤ (574553824197433474155942103752345327069954459224169546364094150699567846471032777525867219028424293356503004108923193276603646905828856358667286862074304708677998153206793465327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48913114500837219624815170705492110785428724092608492361344598221948027161604139119800796613073204400947413198504219479593316738777002825545678143260030661523317403129586122752 rfl
  have hInt114 : (574553824197433474155942103752345327069954459224169546364094150699567846471032777525867219028424293356503004108923193276603646905828856358667286862074304708677998153206793465327 : Int) * 1099511627776 < ((3886302281465 : Int)+1) * 162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113639503575504828934086117796734197076008577937321459409327412952387658081205223496593370123705660092011444092506731758504607811475114684606575764411366509676682596870413877247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2))))) + ((q11EdgeS003G025082F03LogK : Rat) * L2.lo))) = N3.frac (3886302281465) 1099511627776 := root129_rdn_cert (3886302281465 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3886302281467 : Int)-1) * 162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000 < (574553824197571480639577932081128685065410539001172581974362223154085401056956199077093668488405031984836889289188868902835648390485263741315124199344235427955413666214388732433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38100229890566683640597545446524490052314196801820424779176754583207227791227191431824728722485909280184755846249386058510561551832212983124461287046266711618490990241154859007 rfl
  have hInt118 : (574553824197571480639577932081128685065410539001172581974362223154085401056956199077093668488405031984836889289188868902835648390485263741315124199344235427955413666214388732433 : Int) * 1099511627776 ≤ (3886302281467 : Int) * 162552618076342048558901288502226307861437302029929951770672011174335685242809362616394166736778864492958857291010951238097924550252117510152253907671397171200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124452388185775364918303743055701817809123105228109526991495256591128457451582171184569438014292955212774101444761565179587362998419904527027792620625130459581509009758845140992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2))))) + ((q11EdgeS003G025082F03LogUp - q11EdgeS003G025082F03LogDown) / q11EdgeS003G025082F03LogDown)) + ((q11EdgeS003G025082F03LogK : Rat) * L2.hi))) = N3.frac (3886302281467) 1099511627776 := root129_rup_cert (3886302281467 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G025082F03LogPositive.lo = N3.frac (3886302281465) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G025082F03LogPositive.hi = N3.frac (3886302281467) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3886302281465 : Int) * 1099511627776 = (3886302281465 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2))))) + ((q11EdgeS003G025082F03LogK : Rat) * L2.lo))) = q11EdgeS003G025082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3886302281467 : Int) * 1099511627776 = (3886302281467 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082F03LogY * q11EdgeS003G025082F03LogP6) / ((1 : Rat) - (q11EdgeS003G025082F03LogY ^ 2))))) + ((q11EdgeS003G025082F03LogUp - q11EdgeS003G025082F03LogDown) / q11EdgeS003G025082F03LogDown)) + ((q11EdgeS003G025082F03LogK : Rat) * L2.hi))) = q11EdgeS003G025082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G025082F03LogValue : QI := ⟨((3886302281465 : Rat) / 1099511627776), ((3886302281467 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082F03LogValue_exact : logI q11EdgeS003G025082F03LogArgument = q11EdgeS003G025082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082F03LogArgument q11EdgeS003G025082F03LogK q11EdgeS003G025082F03LogPositive q11EdgeS003G025082F03LogValue q11EdgeS003G025082F03LogK_exact q11EdgeS003G025082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F03LogArgument = N3.frac (900195084525147362429846559827039653221278521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (900195084525147362429846559827039653221278521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900195084525147362429846559827039653221278520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082F03LogPositive.lo = N3.frac (3886302281465) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082F03LogPositive.hi = N3.frac (3886302281467) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082F03LogValue.lo = N3.frac (3886302281465) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082F03LogValue.hi = N3.frac (3886302281467) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3886302281465 : Int) * 1099511627776 = (3886302281465 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082F03LogPositive.lo = q11EdgeS003G025082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3886302281467 : Int) * 1099511627776 = (3886302281467 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082F03LogPositive.hi = q11EdgeS003G025082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082F03AtanMagnitude : Rat := ((29948829065857805653461 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082F03AtanReduced : Rat := ((1806300669650000000000 : Rat) / 29948829065857805653461)
def q11EdgeS003G025082F03AtanRatio : Rat := ((1806300669650000000000 : Rat) / 29948829065857805653461)
def q11EdgeS003G025082F03AtanDown : Rat := ((66314732545 : Rat) / 1099511627776)
def q11EdgeS003G025082F03AtanUp : Rat := ((33157366273 : Rat) / 549755813888)
def q11EdgeS003G025082F03AtanIndex : Nat := 0
theorem q11EdgeS003G025082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082F03AtanArgument = q11EdgeS003G025082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082F03AtanArgument = N3.frac (29948829065857805653461) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (29948829065857805653461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29948829065857805653461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082F03AtanMagnitude = N3.frac (29948829065857805653461) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29948829065857805653461 : Int) * 1806300669650000000000 = (29948829065857805653461 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082F03AtanArgument = q11EdgeS003G025082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082F03AtanMagnitude = q11EdgeS003G025082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G025082F03AtanMagnitude = N3.frac (29948829065857805653461) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (29948829065857805653461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28142528396207805653460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (29948829065857805653461 : Int) = (1806300669650000000000 : Int) * 1 * (29948829065857805653461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082F03AtanMagnitude) = N3.frac (1806300669650000000000) (29948829065857805653461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082F03AtanReduced = N3.frac (1806300669650000000000) (29948829065857805653461) := rfl
  have hInt14 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 29948829065857805653461 = (1806300669650000000000 : Int) * 29948829065857805653461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082F03AtanMagnitude) = q11EdgeS003G025082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082F03AtanIndex_exact : atIdx q11EdgeS003G025082F03AtanReduced = q11EdgeS003G025082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G025082F03AtanReduced = N3.frac (1806300669650000000000) (29948829065857805653461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29948829065857805653461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29948829065857805653460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1806300669650000000000 : Int) * 8 < (1 : Int) * 29948829065857805653461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15498423708657805653460 rfl
  have hBridge13 : q11EdgeS003G025082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G025082F03AtanIndex]
theorem q11EdgeS003G025082F03AtanRatio_exact : (q11EdgeS003G025082F03AtanReduced - (q11EdgeS003G025082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082F03AtanReduced * ((q11EdgeS003G025082F03AtanIndex : Rat) / 4)) = q11EdgeS003G025082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G025082F03AtanReduced = N3.frac (1806300669650000000000) (29948829065857805653461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G025082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G025082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G025082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 1 - (0 : Int) * 29948829065857805653461) * (29948829065857805653461 : Int) = (1806300669650000000000 : Int) * 29948829065857805653461 * 1 := rfl
  have hBridge16 : (q11EdgeS003G025082F03AtanReduced - ((q11EdgeS003G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1806300669650000000000) (29948829065857805653461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29948829065857805653461 * 1 := rfl
  have hBridge22 : (q11EdgeS003G025082F03AtanReduced * ((q11EdgeS003G025082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082F03AtanReduced * ((q11EdgeS003G025082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1806300669650000000000 : Int) * 1 * (29948829065857805653461 : Int) = (1806300669650000000000 : Int) * 29948829065857805653461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082F03AtanReduced - ((q11EdgeS003G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082F03AtanReduced * ((q11EdgeS003G025082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1806300669650000000000) (29948829065857805653461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082F03AtanRatio = N3.frac (1806300669650000000000) (29948829065857805653461) := rfl
  have hInt35 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29948829065857805653461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1806300669650000000000 : Int) * 29948829065857805653461 = (1806300669650000000000 : Int) * 29948829065857805653461 := rfl
  have hBridge38 : ((q11EdgeS003G025082F03AtanReduced - ((q11EdgeS003G025082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082F03AtanReduced * ((q11EdgeS003G025082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082F03AtanDown_exact : rdn q11EdgeS003G025082F03AtanRatio = q11EdgeS003G025082F03AtanDown := by
  have hBridge1 : q11EdgeS003G025082F03AtanRatio = N3.frac (1806300669650000000000) (29948829065857805653461) := rfl
  have hInt2 : 0 < (29948829065857805653461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (66314732545 : Int) * 29948829065857805653461 ≤ (1806300669650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1467767288544831411755 rfl
  have hInt4 : (1806300669650000000000 : Int) * 1099511627776 < ((66314732545 : Int)+1) * 29948829065857805653461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28481061777312974241705 rfl
  have hBridge5 : (rdn q11EdgeS003G025082F03AtanRatio) = N3.frac (66314732545) 1099511627776 := root129_rdn_cert (66314732545 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66314732545 : Int) * 1099511627776 = (66314732545 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082F03AtanRatio) = q11EdgeS003G025082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082F03AtanUp_exact : rup q11EdgeS003G025082F03AtanRatio = q11EdgeS003G025082F03AtanUp := by
  have hBridge1 : q11EdgeS003G025082F03AtanRatio = N3.frac (1806300669650000000000) (29948829065857805653461) := rfl
  have hInt2 : 0 < (29948829065857805653461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((66314732546 : Int)-1) * 29948829065857805653461 < (1806300669650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1467767288544831411754 rfl
  have hInt4 : (1806300669650000000000 : Int) * 1099511627776 ≤ (66314732546 : Int) * 29948829065857805653461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28481061777312974241706 rfl
  have hBridge5 : (rup q11EdgeS003G025082F03AtanRatio) = N3.frac (66314732546) 1099511627776 := root129_rup_cert (66314732546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082F03AtanUp = N3.frac (33157366273) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (66314732546 : Int) * 549755813888 = (33157366273 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082F03AtanRatio) = q11EdgeS003G025082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082F03AtanH0 : Rat := ((1787334034520749372001695791558851722069225346498679286754645853461790403622699074443178600990990866576947188511189633017793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G025082F03AtanH1 : Rat := ((492338878573351094907494112392546726164353351699387234795444757997401561103316729074515436949987391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G025082F03AtanH2 : Rat := ((1221252544348178356046198949028695459914735516621070461810868898298352989893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G025082F03AtanH3 : Rat := ((144280515738808623022667307028298101163957260251199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G025082F03AtanH4 : Rat := ((13258605221988286982174711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G025082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082F03AtanP1 : Rat := ((4397643752514882177025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G025082F03AtanP2 : Rat := ((19339270574033174281885402051818003437850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G025082F03AtanP3 : Rat := ((85047222418091888056694147322013819889585776809714464086756890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G025082F03AtanP4 : Rat := ((374007386335665422302960974814744886292824770547193475784416368437599191316919812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G025082F03AtanP5 : Rat := ((1644751245913458956452995432031256742495823337752134709414687018941895004925300636533101240603480658212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G025082F03AtanP6 : Rat := ((7233030041032391414714458325603299842471264276784420281631454934909830035271567883086327501164126841279414388983758070918212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G025082F03AtanH6_exact : hsum (-q11EdgeS003G025082F03AtanDown ^ 2) 6 0 = q11EdgeS003G025082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge8 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (-4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082F03AtanH5_exact : hsum (-q11EdgeS003G025082F03AtanDown ^ 2) 5 1 = q11EdgeS003G025082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge8 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (-4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4397643752514882177025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH6)) = q11EdgeS003G025082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F03AtanDown ^ 2) 5 0 q11EdgeS003G025082F03AtanH6 q11EdgeS003G025082F03AtanH5 q11EdgeS003G025082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9475d4277f7df2ec : q11EdgeS003G025082F03AtanH4 = N3.frac (13258605221988286982174711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanH4_exact : hsum (-q11EdgeS003G025082F03AtanDown ^ 2) 4 2 = q11EdgeS003G025082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge8 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (-4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F03AtanH4 = N3.frac (13258605221988286982174711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9475d4277f7df2ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4397643752514882177025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4397643752514882177025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH5) = N3.frac (-4397643752514882177025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4397643752514882177025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13258605221988286982174711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH5)) = N3.frac (13258605221988286982174711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13258605221988286982174711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13258605221988286982174711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH5)) = q11EdgeS003G025082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F03AtanDown ^ 2) 4 1 q11EdgeS003G025082F03AtanH5 q11EdgeS003G025082F03AtanH4 q11EdgeS003G025082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9e57fb8687e76957 : q11EdgeS003G025082F03AtanH3 = N3.frac (144280515738808623022667307028298101163957260251199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanH3_exact : hsum (-q11EdgeS003G025082F03AtanDown ^ 2) 3 3 = q11EdgeS003G025082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge8 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (-4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F03AtanH3 = N3.frac (144280515738808623022667307028298101163957260251199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e57fb8687e76957
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F03AtanH4 = N3.frac (13258605221988286982174711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9475d4277f7df2ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4397643752514882177025 : Int) * (13258605221988286982174711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-58306622421537982785355915801988254568580214775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH4) = N3.frac (-58306622421537982785355915801988254568580214775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-58306622421537982785355915801988254568580214775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144280515738808623022667307028298101163957260251199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH4)) = N3.frac (144280515738808623022667307028298101163957260251199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144280515738808623022667307028298101163957260251199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144280515738808623022667307028298101163957260251199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH4)) = q11EdgeS003G025082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F03AtanDown ^ 2) 3 2 q11EdgeS003G025082F03AtanH4 q11EdgeS003G025082F03AtanH3 q11EdgeS003G025082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_edba416ac8b26023 : q11EdgeS003G025082F03AtanH2 = N3.frac (1221252544348178356046198949028695459914735516621070461810868898298352989893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanH2_exact : hsum (-q11EdgeS003G025082F03AtanDown ^ 2) 2 4 = q11EdgeS003G025082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge8 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (-4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F03AtanH2 = N3.frac (1221252544348178356046198949028695459914735516621070461810868898298352989893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edba416ac8b26023
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F03AtanH3 = N3.frac (144280515738808623022667307028298101163957260251199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e57fb8687e76957
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4397643752514882177025 : Int) * (144280515738808623022667307028298101163957260251199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-634494308648396871005243797229414310742164782746695233480839839486502975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH3) = N3.frac (-634494308648396871005243797229414310742164782746695233480839839486502975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-634494308648396871005243797229414310742164782746695233480839839486502975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221252544348178356046198949028695459914735516621070461810868898298352989893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH3)) = N3.frac (1221252544348178356046198949028695459914735516621070461810868898298352989893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221252544348178356046198949028695459914735516621070461810868898298352989893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221252544348178356046198949028695459914735516621070461810868898298352989893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH3)) = q11EdgeS003G025082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F03AtanDown ^ 2) 2 3 q11EdgeS003G025082F03AtanH3 q11EdgeS003G025082F03AtanH2 q11EdgeS003G025082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6f362811e4628006 : q11EdgeS003G025082F03AtanH1 = N3.frac (492338878573351094907494112392546726164353351699387234795444757997401561103316729074515436949987391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanH1_exact : hsum (-q11EdgeS003G025082F03AtanDown ^ 2) 1 5 = q11EdgeS003G025082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge8 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (-4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F03AtanH1 = N3.frac (492338878573351094907494112392546726164353351699387234795444757997401561103316729074515436949987391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f362811e4628006
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F03AtanH2 = N3.frac (1221252544348178356046198949028695459914735516621070461810868898298352989893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_edba416ac8b26023
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4397643752514882177025 : Int) * (1221252544348178356046198949028695459914735516621070461810868898298352989893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1074126724379134125755901732619812308871392964999555062321853409531195552011237980788805132361665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH2) = N3.frac (-1074126724379134125755901732619812308871392964999555062321853409531195552011237980788805132361665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1074126724379134125755901732619812308871392964999555062321853409531195552011237980788805132361665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492338878573351094907494112392546726164353351699387234795444757997401561103316729074515436949987391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH2)) = N3.frac (492338878573351094907494112392546726164353351699387234795444757997401561103316729074515436949987391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492338878573351094907494112392546726164353351699387234795444757997401561103316729074515436949987391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492338878573351094907494112392546726164353351699387234795444757997401561103316729074515436949987391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH2)) = q11EdgeS003G025082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F03AtanDown ^ 2) 1 4 q11EdgeS003G025082F03AtanH2 q11EdgeS003G025082F03AtanH1 q11EdgeS003G025082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_76b6bfd307701224 : q11EdgeS003G025082F03AtanH0 = N3.frac (1787334034520749372001695791558851722069225346498679286754645853461790403622699074443178600990990866576947188511189633017793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanH0_exact : hsum (-q11EdgeS003G025082F03AtanDown ^ 2) 0 6 = q11EdgeS003G025082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge8 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (-4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F03AtanH0 = N3.frac (1787334034520749372001695791558851722069225346498679286754645853461790403622699074443178600990990866576947188511189633017793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76b6bfd307701224
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F03AtanH1 = N3.frac (492338878573351094907494112392546726164353351699387234795444757997401561103316729074515436949987391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f362811e4628006
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4397643752514882177025 : Int) * (492338878573351094907494112392546726164353351699387234795444757997401561103316729074515436949987391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2165130993478280629856194639235506841260767931972607637001080620878398434971873435165628832144650608133709665924379891775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH1) = N3.frac (-2165130993478280629856194639235506841260767931972607637001080620878398434971873435165628832144650608133709665924379891775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2165130993478280629856194639235506841260767931972607637001080620878398434971873435165628832144650608133709665924379891775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787334034520749372001695791558851722069225346498679286754645853461790403622699074443178600990990866576947188511189633017793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH1)) = N3.frac (1787334034520749372001695791558851722069225346498679286754645853461790403622699074443178600990990866576947188511189633017793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787334034520749372001695791558851722069225346498679286754645853461790403622699074443178600990990866576947188511189633017793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787334034520749372001695791558851722069225346498679286754645853461790403622699074443178600990990866576947188511189633017793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082F03AtanDown ^ 2)) * q11EdgeS003G025082F03AtanH1)) = q11EdgeS003G025082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F03AtanDown ^ 2) 0 5 q11EdgeS003G025082F03AtanH1 q11EdgeS003G025082F03AtanH0 q11EdgeS003G025082F03AtanH1_exact hBridge33
theorem q11EdgeS003G025082F03AtanP0_exact : (q11EdgeS003G025082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G025082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_18850a0238cd05f9 : q11EdgeS003G025082F03AtanP1 = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanP1_exact : (q11EdgeS003G025082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G025082F03AtanP1 = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18850a0238cd05f9
  have hBridge2 : q11EdgeS003G025082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge10 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4397643752514882177025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F03AtanP0 * (q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4397643752514882177025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4397643752514882177025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F03AtanP0 * (q11EdgeS003G025082F03AtanDown ^ 2)) = q11EdgeS003G025082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03AtanDown ^ 2) 0 q11EdgeS003G025082F03AtanP0 q11EdgeS003G025082F03AtanP1 q11EdgeS003G025082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_95b30badebfb4de0 : q11EdgeS003G025082F03AtanP2 = N3.frac (19339270574033174281885402051818003437850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanP2_exact : (q11EdgeS003G025082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G025082F03AtanP2 = N3.frac (19339270574033174281885402051818003437850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95b30badebfb4de0
  have hBridge2 : q11EdgeS003G025082F03AtanP1 = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18850a0238cd05f9
  have hBridge3 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge10 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4397643752514882177025 : Int) * (4397643752514882177025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19339270574033174281885402051818003437850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F03AtanP1 * (q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (19339270574033174281885402051818003437850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19339270574033174281885402051818003437850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19339270574033174281885402051818003437850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F03AtanP1 * (q11EdgeS003G025082F03AtanDown ^ 2)) = q11EdgeS003G025082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03AtanDown ^ 2) 1 q11EdgeS003G025082F03AtanP1 q11EdgeS003G025082F03AtanP2 q11EdgeS003G025082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bbc95ff78d3b9eca : q11EdgeS003G025082F03AtanP3 = N3.frac (85047222418091888056694147322013819889585776809714464086756890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanP3_exact : (q11EdgeS003G025082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G025082F03AtanP3 = N3.frac (85047222418091888056694147322013819889585776809714464086756890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bbc95ff78d3b9eca
  have hBridge2 : q11EdgeS003G025082F03AtanP2 = N3.frac (19339270574033174281885402051818003437850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95b30badebfb4de0
  have hBridge3 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge10 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19339270574033174281885402051818003437850625 : Int) * (4397643752514882177025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (85047222418091888056694147322013819889585776809714464086756890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F03AtanP2 * (q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (85047222418091888056694147322013819889585776809714464086756890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85047222418091888056694147322013819889585776809714464086756890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (85047222418091888056694147322013819889585776809714464086756890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F03AtanP2 * (q11EdgeS003G025082F03AtanDown ^ 2)) = q11EdgeS003G025082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03AtanDown ^ 2) 2 q11EdgeS003G025082F03AtanP2 q11EdgeS003G025082F03AtanP3 q11EdgeS003G025082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cfff0ca5aa734b17 : q11EdgeS003G025082F03AtanP4 = N3.frac (374007386335665422302960974814744886292824770547193475784416368437599191316919812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanP4_exact : (q11EdgeS003G025082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G025082F03AtanP4 = N3.frac (374007386335665422302960974814744886292824770547193475784416368437599191316919812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfff0ca5aa734b17
  have hBridge2 : q11EdgeS003G025082F03AtanP3 = N3.frac (85047222418091888056694147322013819889585776809714464086756890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bbc95ff78d3b9eca
  have hBridge3 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge10 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85047222418091888056694147322013819889585776809714464086756890625 : Int) * (4397643752514882177025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (374007386335665422302960974814744886292824770547193475784416368437599191316919812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F03AtanP3 * (q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (374007386335665422302960974814744886292824770547193475784416368437599191316919812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374007386335665422302960974814744886292824770547193475784416368437599191316919812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (374007386335665422302960974814744886292824770547193475784416368437599191316919812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F03AtanP3 * (q11EdgeS003G025082F03AtanDown ^ 2)) = q11EdgeS003G025082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03AtanDown ^ 2) 3 q11EdgeS003G025082F03AtanP3 q11EdgeS003G025082F03AtanP4 q11EdgeS003G025082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_42d9eacc5ed3b2ae : q11EdgeS003G025082F03AtanP5 = N3.frac (1644751245913458956452995432031256742495823337752134709414687018941895004925300636533101240603480658212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanP5_exact : (q11EdgeS003G025082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G025082F03AtanP5 = N3.frac (1644751245913458956452995432031256742495823337752134709414687018941895004925300636533101240603480658212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42d9eacc5ed3b2ae
  have hBridge2 : q11EdgeS003G025082F03AtanP4 = N3.frac (374007386335665422302960974814744886292824770547193475784416368437599191316919812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cfff0ca5aa734b17
  have hBridge3 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge10 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (374007386335665422302960974814744886292824770547193475784416368437599191316919812890625 : Int) * (4397643752514882177025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1644751245913458956452995432031256742495823337752134709414687018941895004925300636533101240603480658212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F03AtanP4 * (q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (1644751245913458956452995432031256742495823337752134709414687018941895004925300636533101240603480658212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1644751245913458956452995432031256742495823337752134709414687018941895004925300636533101240603480658212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1644751245913458956452995432031256742495823337752134709414687018941895004925300636533101240603480658212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F03AtanP4 * (q11EdgeS003G025082F03AtanDown ^ 2)) = q11EdgeS003G025082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03AtanDown ^ 2) 4 q11EdgeS003G025082F03AtanP4 q11EdgeS003G025082F03AtanP5 q11EdgeS003G025082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_105e48d080cdd21b : q11EdgeS003G025082F03AtanP6 = N3.frac (7233030041032391414714458325603299842471264276784420281631454934909830035271567883086327501164126841279414388983758070918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanP6_exact : (q11EdgeS003G025082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G025082F03AtanP6 = N3.frac (7233030041032391414714458325603299842471264276784420281631454934909830035271567883086327501164126841279414388983758070918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_105e48d080cdd21b
  have hBridge2 : q11EdgeS003G025082F03AtanP5 = N3.frac (1644751245913458956452995432031256742495823337752134709414687018941895004925300636533101240603480658212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42d9eacc5ed3b2ae
  have hBridge3 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66314732545 : Int) * (66314732545 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4397643752514882177025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F03AtanDown ^ 2) = (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanDown) := pow_two q11EdgeS003G025082F03AtanDown
  have hBridge10 : (q11EdgeS003G025082F03AtanDown ^ 2) = N3.frac (4397643752514882177025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1644751245913458956452995432031256742495823337752134709414687018941895004925300636533101240603480658212890625 : Int) * (4397643752514882177025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7233030041032391414714458325603299842471264276784420281631454934909830035271567883086327501164126841279414388983758070918212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F03AtanP5 * (q11EdgeS003G025082F03AtanDown ^ 2)) = N3.frac (7233030041032391414714458325603299842471264276784420281631454934909830035271567883086327501164126841279414388983758070918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7233030041032391414714458325603299842471264276784420281631454934909830035271567883086327501164126841279414388983758070918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7233030041032391414714458325603299842471264276784420281631454934909830035271567883086327501164126841279414388983758070918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F03AtanP5 * (q11EdgeS003G025082F03AtanDown ^ 2)) = q11EdgeS003G025082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F03AtanDown ^ 2) 5 q11EdgeS003G025082F03AtanP5 q11EdgeS003G025082F03AtanP6 q11EdgeS003G025082F03AtanP5_exact hBridge19
def q11EdgeS003G025082F03AtanSeries : QI := ⟨((1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155 : Rat) / (9009 * 2 ^ 520)), ((1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G025082F03AtanShifted : QI := ⟨((1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155 : Rat) / (9009 * 2 ^ 520)), ((1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G025082F03AtanPositive : QI := ⟨((4454627202151491608529502868072003673139173940248123787835047323098678153196361484496846914020848444055222904943030660647974446760719381563289688341642663933220738066302249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4454627202154173769636399513377389070271108270807154090261751308000518478524385109715989871966888333499114312493789184904336563051664407734789735836167720077181948179082499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G025082F03AtanValue : QI := ⟨((830437164209 : Rat) / 549755813888), ((415218582105 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b57830c9d3682d3c : q11EdgeS003G025082F03AtanSeries.lo = N3.frac (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e4ea079df9c61ab : q11EdgeS003G025082F03AtanSeries.hi = N3.frac (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanSeries_exact : atser q11EdgeS003G025082F03AtanRatio = q11EdgeS003G025082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082F03AtanRatio q11EdgeS003G025082F03AtanDown q11EdgeS003G025082F03AtanUp q11EdgeS003G025082F03AtanH0 q11EdgeS003G025082F03AtanP6 q11EdgeS003G025082F03AtanSeries
    q11EdgeS003G025082F03AtanDown_exact q11EdgeS003G025082F03AtanUp_exact q11EdgeS003G025082F03AtanH0_exact q11EdgeS003G025082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F03AtanDown = N3.frac (66314732545) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082F03AtanUp = N3.frac (33157366273) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G025082F03AtanH0 = N3.frac (1787334034520749372001695791558851722069225346498679286754645853461790403622699074443178600990990866576947188511189633017793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_76b6bfd307701224
  have hBridge7 : q11EdgeS003G025082F03AtanP6 = N3.frac (7233030041032391414714458325603299842471264276784420281631454934909830035271567883086327501164126841279414388983758070918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_105e48d080cdd21b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (66314732545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66314732545 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G025082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (66314732545 : Int) * (1787334034520749372001695791558851722069225346498679286754645853461790403622699074443178600990990866576947188511189633017793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (118526578467819291857269167703677320576333352828394869096865700808511892993086888212718433724384831271588032468709237253351644021173185 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanH0) = N3.frac (118526578467819291857269167703677320576333352828394869096865700808511892993086888212718433724384831271588032468709237253351644021173185) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66314732545 : Int) * (7233030041032391414714458325603299842471264276784420281631454934909830035271567883086327501164126841279414388983758070918212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (479656452661013412348543481406931354822922522362971683599263510267765762480441940609681637385977247627900030819682510821926430411168212890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanP6) = N3.frac (479656452661013412348543481406931354822922522362971683599263510267765762480441940609681637385977247627900030819682510821926430411168212890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (479656452661013412348543481406931354822922522362971683599263510267765762480441940609681637385977247627900030819682510821926430411168212890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (479656452661013412348543481406931354822922522362971683599263510267765762480441940609681637385977247627900030819682510821926430411168212890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanP6) / (13 : Rat)) = N3.frac (479656452661013412348543481406931354822922522362971683599263510267765762480441940609681637385977247627900030819682510821926430411168212890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((118526578467819291857269167703677320576333352828394869096865700808511892993086888212718433724384831271588032468709237253351644021173185 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (479656452661013412348543481406931354822922522362971683599263510267765762480441940609681637385977247627900030819682510821926430411168212890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanH0) - ((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanP6) / (13 : Rat))) = N3.frac (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((118526578467819291857269167703677320576333352828394869096865700808511892993086888212718433724384831271588032468709237253351644021173185 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (479656452661013412348543481406931354822922522362971683599263510267765762480441940609681637385977247627900030819682510821926430411168212890625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1862767933264239575942554335937966059647442713658312034530983938192846833423211066498758414795798540525994152091437551630023732528462130113223299024908939380405 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanH0) + ((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanP6) / (13 : Rat))) = N3.frac (1862767933264239575942554335937966059647442713658312034530983938192846833423211066498758414795798540525994152091437551630023732528462130113223299024908939380405) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33157366273 : Int) * 1099511627776 - (66314732545 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G025082F03AtanUp - q11EdgeS003G025082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1862767933264239575942554335937966059647442713658312034530983938192846833423211066498758414795798540525994152091437551630023732528462130113223299024908939380405 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanH0) + ((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G025082F03AtanUp - q11EdgeS003G025082F03AtanDown)) = N3.frac (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G025082F03AtanSeries.lo = N3.frac (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b57830c9d3682d3c
  have hBridge52 : q11EdgeS003G025082F03AtanSeries.hi = N3.frac (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e4ea079df9c61ab
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanH0) - ((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanP6) / (13 : Rat))) = q11EdgeS003G025082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanH0) + ((q11EdgeS003G025082F03AtanDown * q11EdgeS003G025082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G025082F03AtanUp - q11EdgeS003G025082F03AtanDown)) = q11EdgeS003G025082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c1c5e333ebb631d : q11EdgeS003G025082F03AtanShifted.lo = N3.frac (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d766c9249642c6f6 : q11EdgeS003G025082F03AtanShifted.hi = N3.frac (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanShifted_exact : atanS q11EdgeS003G025082F03AtanReduced = q11EdgeS003G025082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082F03AtanReduced q11EdgeS003G025082F03AtanRatio q11EdgeS003G025082F03AtanIndex q11EdgeS003G025082F03AtanSeries q11EdgeS003G025082F03AtanShifted
    q11EdgeS003G025082F03AtanIndex_exact q11EdgeS003G025082F03AtanRatio_exact q11EdgeS003G025082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F03AtanSeries.lo = N3.frac (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b57830c9d3682d3c
  have hBridge5 : q11EdgeS003G025082F03AtanSeries.hi = N3.frac (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e4ea079df9c61ab
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G025082F03AtanSeries.lo) = N3.frac (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G025082F03AtanSeries.hi) = N3.frac (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G025082F03AtanShifted.lo = N3.frac (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c1c5e333ebb631d
  have hBridge17 : q11EdgeS003G025082F03AtanShifted.hi = N3.frac (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d766c9249642c6f6
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G025082F03AtanSeries.lo) = q11EdgeS003G025082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G025082F03AtanSeries.hi) = q11EdgeS003G025082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G025082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d27a9aa788c8f5eb : q11EdgeS003G025082F03AtanPositive.lo = N3.frac (4454627202151491608529502868072003673139173940248123787835047323098678153196361484496846914020848444055222904943030660647974446760719381563289688341642663933220738066302249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2c795ce2adc58bf : q11EdgeS003G025082F03AtanPositive.hi = N3.frac (4454627202154173769636399513377389070271108270807154090261751308000518478524385109715989871966888333499114312493789184904336563051664407734789735836167720077181948179082499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F03AtanPositive_exact : atanP q11EdgeS003G025082F03AtanMagnitude = q11EdgeS003G025082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082F03AtanMagnitude q11EdgeS003G025082F03AtanReduced q11EdgeS003G025082F03AtanShifted q11EdgeS003G025082F03AtanPositive
    q11EdgeS003G025082F03AtanReduced_exact q11EdgeS003G025082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F03AtanMagnitude = N3.frac (29948829065857805653461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (29948829065857805653461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28142528396207805653460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082F03AtanShifted.lo = N3.frac (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c1c5e333ebb631d
  have hBridge24 : q11EdgeS003G025082F03AtanShifted.hi = N3.frac (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d766c9249642c6f6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1862767933292363408632351109950482869090649348906801155198252663290936978472476040493785683267462378208493151259616432452496484794127220926118007187233307575989 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4454627202151491608529502868072003673139173940248123787835047323098678153196361484496846914020848444055222904943030660647974446760719381563289688341642663933220738066302249307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082F03AtanShifted.hi) = N3.frac (4454627202151491608529502868072003673139173940248123787835047323098678153196361484496846914020848444055222904943030660647974446760719381563289688341642663933220738066302249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1862767933264238911138710947773376544566177483651454249960367943114093364843985835375411616903268855507244735126972339360581016448502130923190749145765872974155 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4454627202154173769636399513377389070271108270807154090261751308000518478524385109715989871966888333499114312493789184904336563051664407734789735836167720077181948179082499749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082F03AtanShifted.lo) = N3.frac (4454627202154173769636399513377389070271108270807154090261751308000518478524385109715989871966888333499114312493789184904336563051664407734789735836167720077181948179082499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082F03AtanPositive.lo = N3.frac (4454627202151491608529502868072003673139173940248123787835047323098678153196361484496846914020848444055222904943030660647974446760719381563289688341642663933220738066302249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d27a9aa788c8f5eb
  have hBridge46 : q11EdgeS003G025082F03AtanPositive.hi = N3.frac (4454627202154173769636399513377389070271108270807154090261751308000518478524385109715989871966888333499114312493789184904336563051664407734789735836167720077181948179082499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2c795ce2adc58bf
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4454627202151491608529502868072003673139173940248123787835047323098678153196361484496846914020848444055222904943030660647974446760719381563289688341642663933220738066302249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4454627202151491608529502868072003673139173940248123787835047323098678153196361484496846914020848444055222904943030660647974446760719381563289688341642663933220738066302249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082F03AtanShifted.hi) = q11EdgeS003G025082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4454627202154173769636399513377389070271108270807154090261751308000518478524385109715989871966888333499114312493789184904336563051664407734789735836167720077181948179082499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4454627202154173769636399513377389070271108270807154090261751308000518478524385109715989871966888333499114312493789184904336563051664407734789735836167720077181948179082499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082F03AtanShifted.lo) = q11EdgeS003G025082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082F03AtanValue_exact : atanI q11EdgeS003G025082F03AtanArgument = q11EdgeS003G025082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082F03AtanArgument q11EdgeS003G025082F03AtanMagnitude q11EdgeS003G025082F03AtanPositive q11EdgeS003G025082F03AtanValue
    q11EdgeS003G025082F03AtanMagnitude_exact q11EdgeS003G025082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F03AtanArgument = N3.frac (29948829065857805653461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (29948829065857805653461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29948829065857805653461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082F03AtanPositive.lo = N3.frac (4454627202151491608529502868072003673139173940248123787835047323098678153196361484496846914020848444055222904943030660647974446760719381563289688341642663933220738066302249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d27a9aa788c8f5eb
  have hBridge10 : q11EdgeS003G025082F03AtanPositive.hi = N3.frac (4454627202154173769636399513377389070271108270807154090261751308000518478524385109715989871966888333499114312493789184904336563051664407734789735836167720077181948179082499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2c795ce2adc58bf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660874328418 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4454627202151491608529502868072003673139173940248123787835047323098678153196361484496846914020848444055222904943030660647974446760719381563289688341642663933220738066302249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2685727157785616343922628878136214632986958407002487315027640780233680376928227629325617760069726305794526161719411174770029234696227463734598718801490622400112748749737951232 rfl
  have hInt13 : (4454627202151491608529502868072003673139173940248123787835047323098678153196361484496846914020848444055222904943030660647974446760719381563289688341642663933220738066302249307 : Int) * 1099511627776 < ((1660874328418 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 263270440868017866772253719735769443245014412277709753817856413284126560252743677168720266106680749382707652011107693202174591725960686867144951703778215999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G025082F03AtanPositive.lo) = N3.frac (1660874328418) 1099511627776 := root129_rdn_cert (1660874328418 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660874328420 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4454627202154173769636399513377389070271108270807154090261751308000518478524385109715989871966888333499114312493789184904336563051664407734789735836167720077181948179082499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2685796883733390552745752899817548181251253465017151616110327266168530753431694729729112149373440186531614696609182713954998743430977873499409977160801707705878453218101428223 rfl
  have hInt17 : (4454627202154173769636399513377389070271108270807154090261751308000518478524385109715989871966888333499114312493789184904336563051664407734789735836167720077181948179082499749 : Int) * 1099511627776 ≤ (1660874328420 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 263200714920243657949129698054435894980719354263045452735169927349276183749276576765225876802966868645619117121336154017205082991210277102333693344467130694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G025082F03AtanPositive.hi) = N3.frac (1660874328420) 1099511627776 := root129_rup_cert (1660874328420 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082F03AtanValue.lo = N3.frac (830437164209) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G025082F03AtanValue.hi = N3.frac (415218582105) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660874328418 : Int) * 549755813888 = (830437164209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082F03AtanPositive.lo) = q11EdgeS003G025082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660874328420 : Int) * 274877906944 = (415218582105 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082F03AtanPositive.hi) = q11EdgeS003G025082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082F03 : EV := ⟨⟨((2757968381645 : Rat) / 549755813888), ((5515936763297 : Rat) / 1099511627776)⟩, ⟨((3886302281465 : Rat) / 2199023255552), ((3886302281467 : Rat) / 2199023255552)⟩, ⟨((830437164209 : Rat) / 549755813888), ((415218582105 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G025082F03AtU_exact : edge q11EdgeS003G025082F03U q11EdgeS003G025082Y = q11EdgeS003G025082F03 := by
  refine q11Edge082_exact q11EdgeS003G025082F03U q11EdgeS003G025082Y q11EdgeS003G025082F03LogArgument q11EdgeS003G025082F03AtanArgument q11EdgeS003G025082F03LogValue q11EdgeS003G025082F03AtanValue q11EdgeS003G025082F03
    q11EdgeS003G025082F03LogArgument_exact q11EdgeS003G025082F03AtanArgument_exact q11EdgeS003G025082F03LogValue_exact q11EdgeS003G025082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F03U = N3.frac (29948829065857805653461) (5124434015719686445000) := rfl
  have hBridge5 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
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
  have hInt17 : 0 < (5124434015719686445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5124434015719686444999 rfl
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (29948829065857805653461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29948829065857805653461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082F03LogValue.lo = N3.frac (3886302281465) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082F03LogValue.hi = N3.frac (3886302281467) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3886302281465 : Int) * (2199023255552 : Int) = (3886302281465 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.lo) = N3.frac (3886302281465) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3886302281467 : Int) * (2199023255552 : Int) = (3886302281467 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.hi) = N3.frac (3886302281467) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082F03AtanValue.lo = N3.frac (830437164209) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G025082F03AtanValue.hi = N3.frac (415218582105) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3886302281465 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1687279025913 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.lo) - (1 : Rat)) = N3.frac (1687279025913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29948829065857805653461 : Int) * (1687279025913 : Int) * (11268749572109313630540545392640000 : Int) = (50532031133475500048739340517134893 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.lo) - (1 : Rat))) = N3.frac (50532031133475500048739340517134893) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (830437164209 : Int) * (4401855301605200636929900544 : Int) = (2343780009082755800870078125 : Int) * 1024886803143937289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082F03AtanValue.lo) = N3.frac (2343780009082755800870078125) (4401855301605200636929900544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50532031133475500048739340517134893 : Int) * 4401855301605200636929900544 + (2343780009082755800870078125 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (56532107956727354898966740517134893 : Int) * 11268749572109313630540545392640000 * 4401855301605200636929900544 := rfl
  have hBridge57 : ((q11EdgeS003G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F03AtanValue.lo)) = N3.frac (56532107956727354898966740517134893) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3886302281467 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1687279025915 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.hi) - (1 : Rat)) = N3.frac (1687279025915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2253749914421862726108109078528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29948829065857805653461 : Int) * (1687279025915 : Int) * (2253749914421862726108109078528000 : Int) = (10106406226707079541374211225688363 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.hi) - (1 : Rat))) = N3.frac (10106406226707079541374211225688363) (2253749914421862726108109078528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2200927650802600318464950272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (415218582105 : Int) * (2200927650802600318464950272 : Int) = (1171890004542789072833203125 : Int) * 1024886803143937289 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082F03AtanValue.hi) = N3.frac (1171890004542789072833203125) (2200927650802600318464950272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2253749914421862726108109078528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2200927650802600318464950272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2253749914421862726108109078528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10106406226707079541374211225688363 : Int) * 2200927650802600318464950272 + (1171890004542789072833203125 : Int) * 2253749914421862726108109078528000) * (2253749914421862726108109078528000 : Int) = (11306421591358895551955411225688363 : Int) * 2253749914421862726108109078528000 * 2200927650802600318464950272 := rfl
  have hBridge77 : ((q11EdgeS003G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F03AtanValue.hi)) = N3.frac (11306421591358895551955411225688363) (2253749914421862726108109078528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5515936763290 : Int) * 11268749572109313630540545392640000 ≤ (56532107956727354898966740517134893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3635469482474040289994434011987968 rfl
  have hInt80 : (56532107956727354898966740517134893 : Int) * 1099511627776 < ((5515936763290 : Int)+1) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7633280089635273340546111380652031 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F03AtanValue.lo))) = N3.frac (5515936763290) 1099511627776 := root129_rdn_cert (5515936763290 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2253749914421862726108109078528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5515936763297 : Int)-1) * 2253749914421862726108109078528000 < (11306421591358895551955411225688363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965067600070030933425896122482687 rfl
  have hInt84 : (11306421591358895551955411225688363 : Int) * 1099511627776 ≤ (5515936763297 : Int) * 2253749914421862726108109078528000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288682314351831792682212956045312 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F03AtanValue.hi))) = N3.frac (5515936763297) 1099511627776 := root129_rup_cert (5515936763297 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082F03.g.lo = N3.frac (2757968381645) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5515936763290 : Int) * 549755813888 = (2757968381645 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F03AtanValue.lo))) = q11EdgeS003G025082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082F03.g.hi = N3.frac (5515936763297) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5515936763297 : Int) * 1099511627776 = (5515936763297 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F03AtanValue.hi))) = q11EdgeS003G025082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082F03.l.lo = N3.frac (3886302281465) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3886302281465 : Int) * 2199023255552 = (3886302281465 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.lo) = q11EdgeS003G025082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082F03.l.hi = N3.frac (3886302281467) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3886302281467 : Int) * 2199023255552 = (3886302281467 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F03LogValue.hi) = q11EdgeS003G025082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082F03.a.lo = N3.frac (830437164209) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (830437164209 : Int) * 549755813888 = (830437164209 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G025082F03AtanValue.lo = q11EdgeS003G025082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082F03.a.hi = N3.frac (415218582105) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (415218582105 : Int) * 274877906944 = (415218582105 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G025082F03AtanValue.hi = q11EdgeS003G025082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082F03_exact : edge (q11EdgeS003G025082X + frequencyEdge 3) q11EdgeS003G025082Y = q11EdgeS003G025082F03 := by
  rw [q11EdgeS003G025082F03U_exact]
  exact q11EdgeS003G025082F03AtU_exact

end Li2Lean.P0.Q11Data
end
