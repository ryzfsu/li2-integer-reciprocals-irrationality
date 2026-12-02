/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G006.Coordinates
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
def q11EdgeS001G006082P07U : Rat := ((799860358859245949267 : Rat) / 625795672161820930625)
def q11EdgeS001G006082P07LogArgument : Rat := ((642384458914319923851410079003747937837289 : Rat) / 391620223296465260074460523588341062890625)
def q11EdgeS001G006082P07AtanArgument : Rat := ((799860358859245949267 : Rat) / 51067261918750000000)
theorem q11EdgeS001G006082P07U_exact : q11EdgeS001G006082X - pinnedEdge 7 = q11EdgeS001G006082P07U := by
  have hBridge1 : q11EdgeS001G006082X = N3.frac (12031043920330355969761) (5006365377294567445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006365377294567445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625795672161820930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031043920330355969761 : Int) * 32 - (36 : Int) * 5006365377294567445000) * (625795672161820930625 : Int) = (799860358859245949267 : Int) * 5006365377294567445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G006082X - pinnedEdge 7) = N3.frac (799860358859245949267) (625795672161820930625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G006082P07U = N3.frac (799860358859245949267) (625795672161820930625) := rfl
  have hInt9 : (625795672161820930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625795672161820930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (799860358859245949267 : Int) * 625795672161820930625 = (799860358859245949267 : Int) * 625795672161820930625 := rfl
  have hBridge12 : (q11EdgeS001G006082X - pinnedEdge 7) = q11EdgeS001G006082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G006082P07LogArgument_exact : q11EdgeS001G006082P07U ^ 2 + q11EdgeS001G006082Y ^ 2 = q11EdgeS001G006082P07LogArgument := by
  have hBridge1 : q11EdgeS001G006082P07U = N3.frac (799860358859245949267) (625795672161820930625) := rfl
  have hInt2 : (625795672161820930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625795672161820930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391620223296465260074460523588341062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (799860358859245949267 : Int) * (799860358859245949267 : Int) * (391620223296465260074460523588341062890625 : Int) = (639776593674441709919808516503747937837289 : Int) * 625795672161820930625 * 625795672161820930625 := rfl
  have hBridge6 : (q11EdgeS001G006082P07U * q11EdgeS001G006082P07U) = N3.frac (639776593674441709919808516503747937837289) (391620223296465260074460523588341062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07U ^ 2) = (q11EdgeS001G006082P07U * q11EdgeS001G006082P07U) := pow_two q11EdgeS001G006082P07U
  have hBridge8 : (q11EdgeS001G006082P07U ^ 2) = N3.frac (639776593674441709919808516503747937837289) (391620223296465260074460523588341062890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt10 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81707619070000000 : Int) * (81707619070000000 : Int) * (1002547771638951065790618940386153121 : Int) = (6676135014088227664900000000000000 : Int) * 1001273075458913489 * 1001273075458913489 := rfl
  have hBridge14 : (q11EdgeS001G006082Y * q11EdgeS001G006082Y) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G006082Y ^ 2) = (q11EdgeS001G006082Y * q11EdgeS001G006082Y) := pow_two q11EdgeS001G006082Y
  have hBridge16 : (q11EdgeS001G006082Y ^ 2) = N3.frac (6676135014088227664900000000000000) (1002547771638951065790618940386153121) := hBridge15.trans hBridge14
  have hInt17 : (391620223296465260074460523588341062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002547771638951065790618940386153121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391620223296465260074460523588341062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((639776593674441709919808516503747937837289 : Int) * 1002547771638951065790618940386153121 + (6676135014088227664900000000000000 : Int) * 391620223296465260074460523588341062890625) * (391620223296465260074460523588341062890625 : Int) = (642384458914319923851410079003747937837289 : Int) * 391620223296465260074460523588341062890625 * 1002547771638951065790618940386153121 := rfl
  have hBridge21 : ((q11EdgeS001G006082P07U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = N3.frac (642384458914319923851410079003747937837289) (391620223296465260074460523588341062890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G006082P07LogArgument = N3.frac (642384458914319923851410079003747937837289) (391620223296465260074460523588341062890625) := rfl
  have hInt23 : (391620223296465260074460523588341062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391620223296465260074460523588341062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642384458914319923851410079003747937837289 : Int) * 391620223296465260074460523588341062890625 = (642384458914319923851410079003747937837289 : Int) * 391620223296465260074460523588341062890625 := rfl
  have hBridge26 : ((q11EdgeS001G006082P07U ^ 2) + (q11EdgeS001G006082Y ^ 2)) = q11EdgeS001G006082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G006082P07AtanArgument_exact : q11EdgeS001G006082P07U / q11EdgeS001G006082Y = q11EdgeS001G006082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G006082P07U = N3.frac (799860358859245949267) (625795672161820930625) := rfl
  have hBridge2 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
  have hInt3 : (625795672161820930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51067261918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (81707619070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (799860358859245949267 : Int) * 1001273075458913489 * (51067261918750000000 : Int) = (799860358859245949267 : Int) * 625795672161820930625 * (81707619070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G006082P07U / q11EdgeS001G006082Y) = N3.frac (799860358859245949267) (51067261918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G006082P07AtanArgument = N3.frac (799860358859245949267) (51067261918750000000) := rfl
  have hInt10 : (51067261918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51067261918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799860358859245949267 : Int) * 51067261918750000000 = (799860358859245949267 : Int) * 51067261918750000000 := rfl
  have hBridge13 : (q11EdgeS001G006082P07U / q11EdgeS001G006082Y) = q11EdgeS001G006082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G006082P07LogK : Int := 1
def q11EdgeS001G006082P07LogDown : Rat := ((450889114033 : Rat) / 549755813888)
def q11EdgeS001G006082P07LogUp : Rat := ((901778228067 : Rat) / 1099511627776)
def q11EdgeS001G006082P07LogY : Rat := ((-98866699855 : Rat) / 1000644927921)
theorem q11EdgeS001G006082P07LogK_exact : logRed q11EdgeS001G006082P07LogArgument = q11EdgeS001G006082P07LogK := by
  have hBridge1 : q11EdgeS001G006082P07LogArgument = N3.frac (642384458914319923851410079003747937837289) (391620223296465260074460523588341062890625) := rfl
  have hInt2 : (391620223296465260074460523588341062890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-168725684365942865630265797254812533830391 : Int) * 642384458914319923851410079003747937837289 + (276764965159404801479389141286479787055824 : Int) * 391620223296465260074460523588341062890625 = 1 := rfl
  have hBridge4 : q11EdgeS001G006082P07LogArgument.num = (642384458914319923851410079003747937837289 : Int) ∧ q11EdgeS001G006082P07LogArgument.den = (391620223296465260074460523588341062890625 : Nat) := N3.canonical hInt2 (-168725684365942865630265797254812533830391) (276764965159404801479389141286479787055824) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 642384458914319923851410079003747937837289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (642384458914319923851410079003747937837289 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 642384458914319923851410079003747937837289 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391620223296465260074460523588341062890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391620223296465260074460523588341062890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391620223296465260074460523588341062890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (391620223296465260074460523588341062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391620223296465260074460523588341062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642384458914319923851410079003747937837289 : Int) * 1 * (391620223296465260074460523588341062890625 : Int) = (642384458914319923851410079003747937837289 : Int) * 391620223296465260074460523588341062890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G006082P07LogArgument / pow2z (0 : Int)) = N3.frac (642384458914319923851410079003747937837289) (391620223296465260074460523588341062890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391620223296465260074460523588341062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391620223296465260074460523588341062890624 rfl
  have hInt41 : (4 : Int) * 391620223296465260074460523588341062890625 < (642384458914319923851410079003747937837289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360672483557098731256388142657879561949366 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G006082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G006082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G006082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 642384458914319923851410079003747937837289 : Int) - (Nat.log2 391620223296465260074460523588341062890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G006082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G006082P07LogDown_exact : rdn (q11EdgeS001G006082P07LogArgument / pow2z q11EdgeS001G006082P07LogK) = q11EdgeS001G006082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P07LogArgument = N3.frac (642384458914319923851410079003747937837289) (391620223296465260074460523588341062890625) := rfl
  have hInt10 : (391620223296465260074460523588341062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783240446592930520148921047176682125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642384458914319923851410079003747937837289 : Int) * 1 * (783240446592930520148921047176682125781250 : Int) = (642384458914319923851410079003747937837289 : Int) * 391620223296465260074460523588341062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P07LogArgument / pow2z q11EdgeS001G006082P07LogK) = N3.frac (642384458914319923851410079003747937837289) (783240446592930520148921047176682125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783240446592930520148921047176682125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901778228066 : Int) * 783240446592930520148921047176682125781250 ≤ (642384458914319923851410079003747937837289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 693501927746530753582056116331128494376764 rfl
  have hInt18 : (642384458914319923851410079003747937837289 : Int) * 1099511627776 < ((901778228066 : Int)+1) * 783240446592930520148921047176682125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89738518846399766566864930845553631404485 rfl
  have hBridge19 : (rdn (q11EdgeS001G006082P07LogArgument / pow2z q11EdgeS001G006082P07LogK)) = N3.frac (901778228066) 1099511627776 := root129_rdn_cert (901778228066 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P07LogDown = N3.frac (450889114033) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901778228066 : Int) * 549755813888 = (450889114033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G006082P07LogArgument / pow2z q11EdgeS001G006082P07LogK)) = q11EdgeS001G006082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P07LogUp_exact : rup (q11EdgeS001G006082P07LogArgument / pow2z q11EdgeS001G006082P07LogK) = q11EdgeS001G006082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G006082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G006082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G006082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P07LogArgument = N3.frac (642384458914319923851410079003747937837289) (391620223296465260074460523588341062890625) := rfl
  have hInt10 : (391620223296465260074460523588341062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783240446592930520148921047176682125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642384458914319923851410079003747937837289 : Int) * 1 * (783240446592930520148921047176682125781250 : Int) = (642384458914319923851410079003747937837289 : Int) * 391620223296465260074460523588341062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P07LogArgument / pow2z q11EdgeS001G006082P07LogK) = N3.frac (642384458914319923851410079003747937837289) (783240446592930520148921047176682125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783240446592930520148921047176682125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901778228067 : Int)-1) * 783240446592930520148921047176682125781250 < (642384458914319923851410079003747937837289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 693501927746530753582056116331128494376763 rfl
  have hInt18 : (642384458914319923851410079003747937837289 : Int) * 1099511627776 ≤ (901778228067 : Int) * 783240446592930520148921047176682125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89738518846399766566864930845553631404486 rfl
  have hBridge19 : (rup (q11EdgeS001G006082P07LogArgument / pow2z q11EdgeS001G006082P07LogK)) = N3.frac (901778228067) 1099511627776 := root129_rup_cert (901778228067 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G006082P07LogUp = N3.frac (901778228067) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901778228067 : Int) * 1099511627776 = (901778228067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G006082P07LogArgument / pow2z q11EdgeS001G006082P07LogK)) = q11EdgeS001G006082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G006082P07LogY_exact : logCoordinate q11EdgeS001G006082P07LogDown = q11EdgeS001G006082P07LogY := by
  have hBridge1 : q11EdgeS001G006082P07LogDown = N3.frac (450889114033) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450889114033 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98866699855 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G006082P07LogDown - (1 : Rat)) = N3.frac (-98866699855) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450889114033 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000644927921 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G006082P07LogDown + (1 : Rat)) = N3.frac (1000644927921) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98866699855 : Int) * 549755813888 * (1000644927921 : Int) = (-98866699855 : Int) * 549755813888 * (1000644927921 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G006082P07LogDown - (1 : Rat)) / (q11EdgeS001G006082P07LogDown + (1 : Rat))) = N3.frac (-98866699855) (1000644927921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G006082P07LogDown = ((q11EdgeS001G006082P07LogDown - (1 : Rat)) / (q11EdgeS001G006082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G006082P07LogDown = N3.frac (-98866699855) (1000644927921) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt23 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98866699855 : Int) * 1000644927921 = (-98866699855 : Int) * 1000644927921 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G006082P07LogDown = q11EdgeS001G006082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G006082P07LogH0 : Rat := ((1009762402460019958992082687389471525681802601404405106923694081033652300659848684403864480127729920295682907097644180876 : Rat) / 1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201)
def q11EdgeS001G006082P07LogH1 : Rat := ((337033318970435249979758050163039859211114565538723258043407038472641086018773826195605703337867 : Rat) / 1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561)
def q11EdgeS001G006082P07LogH2 : Rat := ((1010929287644814095787243910502262012054457041018220052719334586178748896 : Rat) / 5019379059369342215269171144406954157959339749660256600968324029409117605)
def q11EdgeS001G006082P07LogH3 : Rat := ((1010255303489547140144909405728553919050112451781 : Rat) / 7018075458445081883723506336879780658766347274567)
def q11EdgeS001G006082P07LogH4 : Rat := ((112143076854305293458524 : Rat) / 1001290271774023285382241)
def q11EdgeS001G006082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P07LogP1 : Rat := ((9774624340218657021025 : Rat) / 1001290271774023285382241)
def q11EdgeS001G006082P07LogP2 : Rat := ((95543280992395016079693524389843527292050625 : Rat) / 1002582208349297411960500905268540094109478182081)
def q11EdgeS001G006082P07LogP3 : Rat := ((933899679932614888268015303137390950698398694080770574825989390625 : Rat) / 1003875811873868443053834228881390831591867949932051320193664805881823521)
def q11EdgeS001G006082P07LogP4 : Rat := ((9128518542791750768661189369746467398765442115756618488335358756812820510402317562890625 : Rat) / 1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561)
def q11EdgeS001G006082P07LogP5 : Rat := ((89227839538509593285507689036892789460111336276467072927925219199561584441969055198972774665370202150400390625 : Rat) / 1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201)
def q11EdgeS001G006082P07LogP6 : Rat := ((872168612178240531438011244953356871416838755343530483104897219265791533579582315514792766836504108598432438579641410925058837890625 : Rat) / 1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441)
theorem q11EdgeS001G006082P07LogH6_exact : hsum (q11EdgeS001G006082P07LogY ^ 2) 6 0 = q11EdgeS001G006082P07LogH6 := by
  have hBridge1 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt2 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge6 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge8 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G006082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G006082P07LogH5_exact : hsum (q11EdgeS001G006082P07LogY ^ 2) 5 1 = q11EdgeS001G006082P07LogH5 := by
  have hBridge1 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt2 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge6 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge8 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9774624340218657021025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1001290271774023285382241 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH6)) = q11EdgeS001G006082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 5 0 q11EdgeS001G006082P07LogH6 q11EdgeS001G006082P07LogH5 q11EdgeS001G006082P07LogH6_exact hBridge32
theorem q11EdgeS001G006082P07LogH4_exact : hsum (q11EdgeS001G006082P07LogY ^ 2) 4 2 = q11EdgeS001G006082P07LogH4 := by
  have hBridge1 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt2 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge6 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge8 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P07LogH4 = N3.frac (112143076854305293458524) (1001290271774023285382241) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9774624340218657021025 : Int) * (1 : Int) * (1001290271774023285382241 : Int) = (888602212747150638275 : Int) * 1001290271774023285382241 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH5) = N3.frac (888602212747150638275) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1001290271774023285382241 + (888602212747150638275 : Int) * 9) * (1001290271774023285382241 : Int) = (112143076854305293458524 : Int) * 9 * 1001290271774023285382241 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH5)) = N3.frac (112143076854305293458524) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112143076854305293458524 : Int) * 1001290271774023285382241 = (112143076854305293458524 : Int) * 1001290271774023285382241 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH5)) = q11EdgeS001G006082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 4 1 q11EdgeS001G006082P07LogH5 q11EdgeS001G006082P07LogH4 q11EdgeS001G006082P07LogH5_exact hBridge32
theorem q11EdgeS001G006082P07LogH3_exact : hsum (q11EdgeS001G006082P07LogY ^ 2) 3 3 = q11EdgeS001G006082P07LogH3 := by
  have hBridge1 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt2 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge6 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge8 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P07LogH3 = N3.frac (1010255303489547140144909405728553919050112451781) (7018075458445081883723506336879780658766347274567) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P07LogH4 = N3.frac (112143076854305293458524) (1001290271774023285382241) := rfl
  have hInt19 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1002582208349297411960500905268540094109478182081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9774624340218657021025 : Int) * (112143076854305293458524 : Int) * (1002582208349297411960500905268540094109478182081 : Int) = (1096156448607104026344071494287689277233467100 : Int) * 1001290271774023285382241 * 1001290271774023285382241 := rfl
  have hBridge23 : ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH4) = N3.frac (1096156448607104026344071494287689277233467100) (1002582208349297411960500905268540094109478182081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1002582208349297411960500905268540094109478182081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7018075458445081883723506336879780658766347274567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1002582208349297411960500905268540094109478182081 + (1096156448607104026344071494287689277233467100 : Int) * 7) * (7018075458445081883723506336879780658766347274567 : Int) = (1010255303489547140144909405728553919050112451781 : Int) * 7 * 1002582208349297411960500905268540094109478182081 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH4)) = N3.frac (1010255303489547140144909405728553919050112451781) (7018075458445081883723506336879780658766347274567) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7018075458445081883723506336879780658766347274567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7018075458445081883723506336879780658766347274567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1010255303489547140144909405728553919050112451781 : Int) * 7018075458445081883723506336879780658766347274567 = (1010255303489547140144909405728553919050112451781 : Int) * 7018075458445081883723506336879780658766347274567 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH4)) = q11EdgeS001G006082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 3 2 q11EdgeS001G006082P07LogH4 q11EdgeS001G006082P07LogH3 q11EdgeS001G006082P07LogH4_exact hBridge32
theorem q11EdgeS001G006082P07LogH2_exact : hsum (q11EdgeS001G006082P07LogY ^ 2) 2 4 = q11EdgeS001G006082P07LogH2 := by
  have hBridge1 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt2 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge6 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge8 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P07LogH2 = N3.frac (1010929287644814095787243910502262012054457041018220052719334586178748896) (5019379059369342215269171144406954157959339749660256600968324029409117605) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P07LogH3 = N3.frac (1010255303489547140144909405728553919050112451781) (7018075458445081883723506336879780658766347274567) := rfl
  have hInt19 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7018075458445081883723506336879780658766347274567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1003875811873868443053834228881390831591867949932051320193664805881823521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9774624340218657021025 : Int) * (1010255303489547140144909405728553919050112451781 : Int) * (1003875811873868443053834228881390831591867949932051320193664805881823521 : Int) = (1410695154189130546681936324174236092517818217233746505133956059385075 : Int) * 1001290271774023285382241 * 7018075458445081883723506336879780658766347274567 := rfl
  have hBridge23 : ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH3) = N3.frac (1410695154189130546681936324174236092517818217233746505133956059385075) (1003875811873868443053834228881390831591867949932051320193664805881823521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1003875811873868443053834228881390831591867949932051320193664805881823521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5019379059369342215269171144406954157959339749660256600968324029409117605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1003875811873868443053834228881390831591867949932051320193664805881823521 + (1410695154189130546681936324174236092517818217233746505133956059385075 : Int) * 5) * (5019379059369342215269171144406954157959339749660256600968324029409117605 : Int) = (1010929287644814095787243910502262012054457041018220052719334586178748896 : Int) * 5 * 1003875811873868443053834228881390831591867949932051320193664805881823521 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH3)) = N3.frac (1010929287644814095787243910502262012054457041018220052719334586178748896) (5019379059369342215269171144406954157959339749660256600968324029409117605) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5019379059369342215269171144406954157959339749660256600968324029409117605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5019379059369342215269171144406954157959339749660256600968324029409117605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1010929287644814095787243910502262012054457041018220052719334586178748896 : Int) * 5019379059369342215269171144406954157959339749660256600968324029409117605 = (1010929287644814095787243910502262012054457041018220052719334586178748896 : Int) * 5019379059369342215269171144406954157959339749660256600968324029409117605 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH3)) = q11EdgeS001G006082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 2 3 q11EdgeS001G006082P07LogH3 q11EdgeS001G006082P07LogH2 q11EdgeS001G006082P07LogH3_exact hBridge32
theorem q11EdgeS001G006082P07LogH1_exact : hsum (q11EdgeS001G006082P07LogY ^ 2) 1 5 = q11EdgeS001G006082P07LogH1 := by
  have hBridge1 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt2 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge6 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge8 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P07LogH1 = N3.frac (337033318970435249979758050163039859211114565538723258043407038472641086018773826195605703337867) (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P07LogH2 = N3.frac (1010929287644814095787243910502262012054457041018220052719334586178748896) (5019379059369342215269171144406954157959339749660256600968324029409117605) := rfl
  have hInt19 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5019379059369342215269171144406954157959339749660256600968324029409117605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9774624340218657021025 : Int) * (1010929287644814095787243910502262012054457041018220052719334586178748896 : Int) * (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) = (1976290804250581584392085235517391928750073104340184465489874252828430940124765002352173507680 : Int) * 1001290271774023285382241 * 5019379059369342215269171144406954157959339749660256600968324029409117605 := rfl
  have hBridge23 : ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH2) = N3.frac (1976290804250581584392085235517391928750073104340184465489874252828430940124765002352173507680) (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 + (1976290804250581584392085235517391928750073104340184465489874252828430940124765002352173507680 : Int) * 3) * (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) = (337033318970435249979758050163039859211114565538723258043407038472641086018773826195605703337867 : Int) * 3 * 1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH2)) = N3.frac (337033318970435249979758050163039859211114565538723258043407038472641086018773826195605703337867) (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (337033318970435249979758050163039859211114565538723258043407038472641086018773826195605703337867 : Int) * 1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 = (337033318970435249979758050163039859211114565538723258043407038472641086018773826195605703337867 : Int) * 1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH2)) = q11EdgeS001G006082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 1 4 q11EdgeS001G006082P07LogH2 q11EdgeS001G006082P07LogH1 q11EdgeS001G006082P07LogH2_exact hBridge32
theorem q11EdgeS001G006082P07LogH0_exact : hsum (q11EdgeS001G006082P07LogY ^ 2) 0 6 = q11EdgeS001G006082P07LogH0 := by
  have hBridge1 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt2 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge6 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge8 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G006082P07LogH0 = N3.frac (1009762402460019958992082687389471525681802601404405106923694081033652300659848684403864480127729920295682907097644180876) (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G006082P07LogH1 = N3.frac (337033318970435249979758050163039859211114565538723258043407038472641086018773826195605703337867) (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561) := rfl
  have hInt19 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9774624340218657021025 : Int) * (337033318970435249979758050163039859211114565538723258043407038472641086018773826195605703337867 : Int) * (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) = (3294374083073094836358371536242815463034046442016767288065871566667647736657085604319382970948306273920137897297653675 : Int) * 1001290271774023285382241 * 1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 := rfl
  have hBridge23 : ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH1) = N3.frac (3294374083073094836358371536242815463034046442016767288065871566667647736657085604319382970948306273920137897297653675) (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 + (3294374083073094836358371536242815463034046442016767288065871566667647736657085604319382970948306273920137897297653675 : Int) * 1) * (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) = (1009762402460019958992082687389471525681802601404405106923694081033652300659848684403864480127729920295682907097644180876 : Int) * 1 * 1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH1)) = N3.frac (1009762402460019958992082687389471525681802601404405106923694081033652300659848684403864480127729920295682907097644180876) (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1009762402460019958992082687389471525681802601404405106923694081033652300659848684403864480127729920295682907097644180876 : Int) * 1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 = (1009762402460019958992082687389471525681802601404405106923694081033652300659848684403864480127729920295682907097644180876 : Int) * 1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G006082P07LogY ^ 2) * q11EdgeS001G006082P07LogH1)) = q11EdgeS001G006082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 0 5 q11EdgeS001G006082P07LogH1 q11EdgeS001G006082P07LogH0 q11EdgeS001G006082P07LogH1_exact hBridge32
theorem q11EdgeS001G006082P07LogP0_exact : (q11EdgeS001G006082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P07LogP0 := by
  have hBridge1 : q11EdgeS001G006082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G006082P07LogP1_exact : (q11EdgeS001G006082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P07LogP1 := by
  have hBridge1 : q11EdgeS001G006082P07LogP1 = N3.frac (9774624340218657021025) (1001290271774023285382241) := rfl
  have hBridge2 : q11EdgeS001G006082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt4 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge8 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge10 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9774624340218657021025 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1 * 1001290271774023285382241 := rfl
  have hBridge15 : (q11EdgeS001G006082P07LogP0 * (q11EdgeS001G006082P07LogY ^ 2)) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9774624340218657021025 : Int) * 1001290271774023285382241 = (9774624340218657021025 : Int) * 1001290271774023285382241 := rfl
  have hBridge19 : (q11EdgeS001G006082P07LogP0 * (q11EdgeS001G006082P07LogY ^ 2)) = q11EdgeS001G006082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 0 q11EdgeS001G006082P07LogP0 q11EdgeS001G006082P07LogP1 q11EdgeS001G006082P07LogP0_exact hBridge19
theorem q11EdgeS001G006082P07LogP2_exact : (q11EdgeS001G006082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P07LogP2 := by
  have hBridge1 : q11EdgeS001G006082P07LogP2 = N3.frac (95543280992395016079693524389843527292050625) (1002582208349297411960500905268540094109478182081) := rfl
  have hBridge2 : q11EdgeS001G006082P07LogP1 = N3.frac (9774624340218657021025) (1001290271774023285382241) := rfl
  have hBridge3 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt4 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge8 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge10 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge9.trans hBridge8
  have hInt11 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002582208349297411960500905268540094109478182081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9774624340218657021025 : Int) * (9774624340218657021025 : Int) * (1002582208349297411960500905268540094109478182081 : Int) = (95543280992395016079693524389843527292050625 : Int) * 1001290271774023285382241 * 1001290271774023285382241 := rfl
  have hBridge15 : (q11EdgeS001G006082P07LogP1 * (q11EdgeS001G006082P07LogY ^ 2)) = N3.frac (95543280992395016079693524389843527292050625) (1002582208349297411960500905268540094109478182081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002582208349297411960500905268540094109478182081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002582208349297411960500905268540094109478182081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95543280992395016079693524389843527292050625 : Int) * 1002582208349297411960500905268540094109478182081 = (95543280992395016079693524389843527292050625 : Int) * 1002582208349297411960500905268540094109478182081 := rfl
  have hBridge19 : (q11EdgeS001G006082P07LogP1 * (q11EdgeS001G006082P07LogY ^ 2)) = q11EdgeS001G006082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 1 q11EdgeS001G006082P07LogP1 q11EdgeS001G006082P07LogP2 q11EdgeS001G006082P07LogP1_exact hBridge19
theorem q11EdgeS001G006082P07LogP3_exact : (q11EdgeS001G006082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P07LogP3 := by
  have hBridge1 : q11EdgeS001G006082P07LogP3 = N3.frac (933899679932614888268015303137390950698398694080770574825989390625) (1003875811873868443053834228881390831591867949932051320193664805881823521) := rfl
  have hBridge2 : q11EdgeS001G006082P07LogP2 = N3.frac (95543280992395016079693524389843527292050625) (1002582208349297411960500905268540094109478182081) := rfl
  have hBridge3 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt4 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge8 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge10 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge9.trans hBridge8
  have hInt11 : (1002582208349297411960500905268540094109478182081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003875811873868443053834228881390831591867949932051320193664805881823521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95543280992395016079693524389843527292050625 : Int) * (9774624340218657021025 : Int) * (1003875811873868443053834228881390831591867949932051320193664805881823521 : Int) = (933899679932614888268015303137390950698398694080770574825989390625 : Int) * 1002582208349297411960500905268540094109478182081 * 1001290271774023285382241 := rfl
  have hBridge15 : (q11EdgeS001G006082P07LogP2 * (q11EdgeS001G006082P07LogY ^ 2)) = N3.frac (933899679932614888268015303137390950698398694080770574825989390625) (1003875811873868443053834228881390831591867949932051320193664805881823521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003875811873868443053834228881390831591867949932051320193664805881823521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003875811873868443053834228881390831591867949932051320193664805881823521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (933899679932614888268015303137390950698398694080770574825989390625 : Int) * 1003875811873868443053834228881390831591867949932051320193664805881823521 = (933899679932614888268015303137390950698398694080770574825989390625 : Int) * 1003875811873868443053834228881390831591867949932051320193664805881823521 := rfl
  have hBridge19 : (q11EdgeS001G006082P07LogP2 * (q11EdgeS001G006082P07LogY ^ 2)) = q11EdgeS001G006082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 2 q11EdgeS001G006082P07LogP2 q11EdgeS001G006082P07LogP3 q11EdgeS001G006082P07LogP2_exact hBridge19
theorem q11EdgeS001G006082P07LogP4_exact : (q11EdgeS001G006082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P07LogP4 := by
  have hBridge1 : q11EdgeS001G006082P07LogP4 = N3.frac (9128518542791750768661189369746467398765442115756618488335358756812820510402317562890625) (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561) := rfl
  have hBridge2 : q11EdgeS001G006082P07LogP3 = N3.frac (933899679932614888268015303137390950698398694080770574825989390625) (1003875811873868443053834228881390831591867949932051320193664805881823521) := rfl
  have hBridge3 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt4 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge8 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge10 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge9.trans hBridge8
  have hInt11 : (1003875811873868443053834228881390831591867949932051320193664805881823521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (933899679932614888268015303137390950698398694080770574825989390625 : Int) * (9774624340218657021025 : Int) * (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) = (9128518542791750768661189369746467398765442115756618488335358756812820510402317562890625 : Int) * 1003875811873868443053834228881390831591867949932051320193664805881823521 * 1001290271774023285382241 := rfl
  have hBridge15 : (q11EdgeS001G006082P07LogP3 * (q11EdgeS001G006082P07LogY ^ 2)) = N3.frac (9128518542791750768661189369746467398765442115756618488335358756812820510402317562890625) (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9128518542791750768661189369746467398765442115756618488335358756812820510402317562890625 : Int) * 1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 = (9128518542791750768661189369746467398765442115756618488335358756812820510402317562890625 : Int) * 1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 := rfl
  have hBridge19 : (q11EdgeS001G006082P07LogP3 * (q11EdgeS001G006082P07LogY ^ 2)) = q11EdgeS001G006082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 3 q11EdgeS001G006082P07LogP3 q11EdgeS001G006082P07LogP4 q11EdgeS001G006082P07LogP3_exact hBridge19
theorem q11EdgeS001G006082P07LogP5_exact : (q11EdgeS001G006082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P07LogP5 := by
  have hBridge1 : q11EdgeS001G006082P07LogP5 = N3.frac (89227839538509593285507689036892789460111336276467072927925219199561584441969055198972774665370202150400390625) (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201) := rfl
  have hBridge2 : q11EdgeS001G006082P07LogP4 = N3.frac (9128518542791750768661189369746467398765442115756618488335358756812820510402317562890625) (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561) := rfl
  have hBridge3 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt4 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge8 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge10 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge9.trans hBridge8
  have hInt11 : (1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9128518542791750768661189369746467398765442115756618488335358756812820510402317562890625 : Int) * (9774624340218657021025 : Int) * (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) = (89227839538509593285507689036892789460111336276467072927925219199561584441969055198972774665370202150400390625 : Int) * 1005171084498554005186097894782567401847093477303149220733751492659437965235947183579760589490561 * 1001290271774023285382241 := rfl
  have hBridge15 : (q11EdgeS001G006082P07LogP4 * (q11EdgeS001G006082P07LogY ^ 2)) = N3.frac (89227839538509593285507689036892789460111336276467072927925219199561584441969055198972774665370202150400390625) (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89227839538509593285507689036892789460111336276467072927925219199561584441969055198972774665370202150400390625 : Int) * 1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 = (89227839538509593285507689036892789460111336276467072927925219199561584441969055198972774665370202150400390625 : Int) * 1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 := rfl
  have hBridge19 : (q11EdgeS001G006082P07LogP4 * (q11EdgeS001G006082P07LogY ^ 2)) = q11EdgeS001G006082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 4 q11EdgeS001G006082P07LogP4 q11EdgeS001G006082P07LogP5 q11EdgeS001G006082P07LogP4_exact hBridge19
theorem q11EdgeS001G006082P07LogP6_exact : (q11EdgeS001G006082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P07LogP6 := by
  have hBridge1 : q11EdgeS001G006082P07LogP6 = N3.frac (872168612178240531438011244953356871416838755343530483104897219265791533579582315514792766836504108598432438579641410925058837890625) (1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441) := rfl
  have hBridge2 : q11EdgeS001G006082P07LogP5 = N3.frac (89227839538509593285507689036892789460111336276467072927925219199561584441969055198972774665370202150400390625) (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201) := rfl
  have hBridge3 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hInt4 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge8 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge10 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge9.trans hBridge8
  have hInt11 : (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89227839538509593285507689036892789460111336276467072927925219199561584441969055198972774665370202150400390625 : Int) * (9774624340218657021025 : Int) * (1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441 : Int) = (872168612178240531438011244953356871416838755343530483104897219265791533579582315514792766836504108598432438579641410925058837890625 : Int) * 1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 * 1001290271774023285382241 := rfl
  have hBridge15 : (q11EdgeS001G006082P07LogP5 * (q11EdgeS001G006082P07LogY ^ 2)) = N3.frac (872168612178240531438011244953356871416838755343530483104897219265791533579582315514792766836504108598432438579641410925058837890625) (1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (872168612178240531438011244953356871416838755343530483104897219265791533579582315514792766836504108598432438579641410925058837890625 : Int) * 1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441 = (872168612178240531438011244953356871416838755343530483104897219265791533579582315514792766836504108598432438579641410925058837890625 : Int) * 1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441 := rfl
  have hBridge19 : (q11EdgeS001G006082P07LogP5 * (q11EdgeS001G006082P07LogY ^ 2)) = q11EdgeS001G006082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07LogY ^ 2) 5 q11EdgeS001G006082P07LogP5 q11EdgeS001G006082P07LogP6 q11EdgeS001G006082P07LogP5_exact hBridge19
def q11EdgeS001G006082P07LogPositive : QI := ⟨((544142167169 : Rat) / 1099511627776), ((544142167171 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P07LogPositive_exact : logPos q11EdgeS001G006082P07LogArgument q11EdgeS001G006082P07LogK = q11EdgeS001G006082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G006082P07LogArgument q11EdgeS001G006082P07LogK q11EdgeS001G006082P07LogDown q11EdgeS001G006082P07LogUp q11EdgeS001G006082P07LogY q11EdgeS001G006082P07LogH0 q11EdgeS001G006082P07LogP6 q11EdgeS001G006082P07LogPositive
    q11EdgeS001G006082P07LogDown_exact q11EdgeS001G006082P07LogUp_exact q11EdgeS001G006082P07LogY_exact q11EdgeS001G006082P07LogH0_exact q11EdgeS001G006082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P07LogDown = N3.frac (450889114033) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G006082P07LogUp = N3.frac (901778228067) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G006082P07LogY = N3.frac (-98866699855) (1000644927921) := rfl
  have hBridge7 : q11EdgeS001G006082P07LogH0 = N3.frac (1009762402460019958992082687389471525681802601404405106923694081033652300659848684403864480127729920295682907097644180876) (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201) := rfl
  have hBridge8 : q11EdgeS001G006082P07LogP6 = N3.frac (872168612178240531438011244953356871416838755343530483104897219265791533579582315514792766836504108598432438579641410925058837890625) (1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450889114033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450889114032 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G006082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000644927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000644927920 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98866699855 : Int) * 1 < (0 : Int) * 1000644927921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98866699854 rfl
  have hBridge16 : q11EdgeS001G006082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G006082P07LogY) = N3.frac (98866699855) (1000644927921) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98866699855) (1000644927921))
  have hInt18 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98866699855 : Int) * (1009762402460019958992082687389471525681802601404405106923694081033652300659848684403864480127729920295682907097644180876 : Int) * (1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121 : Int) = (-99831876368878506922979647375476674816651702028407521181054045097394150163767478330673489158883886092376354828276636408254822972980 : Int) * 1000644927921 * 1006468028376946864155724315853228710218768554962388339635628209466984652923191598799545097156781614021762769200346527201 := rfl
  have hBridge22 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0) = N3.frac (-99831876368878506922979647375476674816651702028407521181054045097394150163767478330673489158883886092376354828276636408254822972980) (1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-99831876368878506922979647375476674816651702028407521181054045097394150163767478330673489158883886092376354828276636408254822972980 : Int) * (1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121 : Int) = (-199663752737757013845959294750953349633303404056815042362108090194788300327534956661346978317767772184752709656553272816509645945960 : Int) * 1 * 1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0)) = N3.frac (-199663752737757013845959294750953349633303404056815042362108090194788300327534956661346978317767772184752709656553272816509645945960) (1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1008416582513060647738085028011845905251369591282809042054707183315792010831595812036726785865411999866225558859288218126137533712389008876318730510231090161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98866699855 : Int) * (872168612178240531438011244953356871416838755343530483104897219265791533579582315514792766836504108598432438579641410925058837890625 : Int) * (1008416582513060647738085028011845905251369591282809042054707183315792010831595812036726785865411999866225558859288218126137533712389008876318730510231090161 : Int) = (86228432403178004383677549292918417281070425817480605689175021857775135019412718544266926291349649562275544628549129887456510023947523193359375 : Int) * 1000644927921 * 1007766645665418505719596362121064004292773118040466516390421396420284759739269180661983079714074824315341425465357668547439826255369532188837441 := rfl
  have hBridge32 : ((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) = N3.frac (86228432403178004383677549292918417281070425817480605689175021857775135019412718544266926291349649562275544628549129887456510023947523193359375) (1008416582513060647738085028011845905251369591282809042054707183315792010831595812036726785865411999866225558859288218126137533712389008876318730510231090161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000644927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98866699855 : Int) * (-98866699855 : Int) * (1001290271774023285382241 : Int) = (9774624340218657021025 : Int) * 1000644927921 * 1000644927921 := rfl
  have hBridge37 : (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) = N3.frac (9774624340218657021025) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G006082P07LogY ^ 2) = (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogY) := pow_two q11EdgeS001G006082P07LogY
  have hBridge39 : (q11EdgeS001G006082P07LogY ^ 2) = N3.frac (9774624340218657021025) (1001290271774023285382241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1001290271774023285382241 - (9774624340218657021025 : Int) * 1) * (1001290271774023285382241 : Int) = (991515647433804628361216 : Int) * 1 * 1001290271774023285382241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2)) = N3.frac (991515647433804628361216) (1001290271774023285382241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1008416582513060647738085028011845905251369591282809042054707183315792010831595812036726785865411999866225558859288218126137533712389008876318730510231090161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1001290271774023285382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (998572390923094979506036545829546381118902808802157794988212084330555555427808593091810029264369275600805037925432103243734289243785971166876099338500571136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (991515647433804628361216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (86228432403178004383677549292918417281070425817480605689175021857775135019412718544266926291349649562275544628549129887456510023947523193359375 : Int) * 1001290271774023285382241 * (998572390923094979506036545829546381118902808802157794988212084330555555427808593091810029264369275600805037925432103243734289243785971166876099338500571136 : Int) = (86228432403178004383677549292918417281070425817480605689175021857775135019412718544266926291349649562275544628549129887456510023947523193359375 : Int) * 1008416582513060647738085028011845905251369591282809042054707183315792010831595812036726785865411999866225558859288218126137533712389008876318730510231090161 * (991515647433804628361216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2))) = N3.frac (86228432403178004383677549292918417281070425817480605689175021857775135019412718544266926291349649562275544628549129887456510023947523193359375) (998572390923094979506036545829546381118902808802157794988212084330555555427808593091810029264369275600805037925432103243734289243785971166876099338500571136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (998572390923094979506036545829546381118902808802157794988212084330555555427808593091810029264369275600805037925432103243734289243785971166876099338500571136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (86228432403178004383677549292918417281070425817480605689175021857775135019412718544266926291349649562275544628549129887456510023947523193359375 : Int) * (499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 : Int) = (86228432403178004383677549292918417281070425817480605689175021857775135019412718544266926291349649562275544628549129887456510023947523193359375 : Int) * 1 * 998572390923094979506036545829546381118902808802157794988212084330555555427808593091810029264369275600805037925432103243734289243785971166876099338500571136 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2)))) = N3.frac (86228432403178004383677549292918417281070425817480605689175021857775135019412718544266926291349649562275544628549129887456510023947523193359375) (499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G006082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G006082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G006082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G006082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901778228067 : Int) * 549755813888 - (450889114033 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G006082P07LogUp - q11EdgeS001G006082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901778228066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450889114033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (901778228066 : Int) = (1 : Int) * 1099511627776 * (450889114033 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G006082P07LogUp - q11EdgeS001G006082P07LogDown) / q11EdgeS001G006082P07LogDown) = N3.frac (1) (901778228066) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-199663752737757013845959294750953349633303404056815042362108090194788300327534956661346978317767772184752709656553272816509645945960 : Int) * 499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 - (86228432403178004383677549292918417281070425817480605689175021857775135019412718544266926291349649562275544628549129887456510023947523193359375 : Int) * 1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121) * (499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 : Int) = (-98984867532506341915339524767090714051514788675523508543888317630641635687806753404685232628953816449772405036135658628963453594637197833927564609641303055 : Int) * 1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121 * 499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2))))) = N3.frac (-98984867532506341915339524767090714051514788675523508543888317630641635687806753404685232628953816449772405036135658628963453594637197833927564609641303055) (499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G006082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (238078210573934311748990189034830661086774542046107720133831997950209511620475910447075373951046294117165812951429391680654117880770199577063584169984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-98984867532506341915339524767090714051514788675523508543888317630641635687806753404685232628953816449772405036135658628963453594637197833927564609641303055 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568) * (238078210573934311748990189034830661086774542046107720133831997950209511620475910447075373951046294117165812951429391680654117880770199577063584169984000000000000000000000 : Int) = (117823577472766429065893620427917555361408805508762473193548999282430736334466252532843998453009705659584304479402523260685173724555508786957421068229486509968406630892453 : Int) * 499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2))))) + ((q11EdgeS001G006082P07LogK : Rat) * L2.lo)) = N3.frac (117823577472766429065893620427917555361408805508762473193548999282430736334466252532843998453009705659584304479402523260685173724555508786957421068229486509968406630892453) (238078210573934311748990189034830661086774542046107720133831997950209511620475910447075373951046294117165812951429391680654117880770199577063584169984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-199663752737757013845959294750953349633303404056815042362108090194788300327534956661346978317767772184752709656553272816509645945960 : Int) * 499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 + (86228432403178004383677549292918417281070425817480605689175021857775135019412718544266926291349649562275544628549129887456510023947523193359375 : Int) * 1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121) * (166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856 : Int) = (-32994955844111295016844389586107786317642983946987122564084452139754428548030401044882135730621760865729901912337035846568785111620761604626556521084861435 : Int) * 1007117127710040977501151736556501080351987456821720406980704057065645147853540259330043553872036680199144849111842109519267310879121 * 499286195461547489753018272914773190559451404401078897494106042165277777713904296545905014632184637800402518962716051621867144621892985583438049669250285568 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2))))) = N3.frac (-32994955844111295016844389586107786317642983946987122564084452139754428548030401044882135730621760865729901912337035846568785111620761604626556521084861435) (166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901778228066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32994955844111295016844389586107786317642983946987122564084452139754428548030401044882135730621760865729901912337035846568785111620761604626556521084861435 : Int) * 901778228066 + (1 : Int) * 166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856) * (166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856 : Int) = (-32994955843926738851436130114355794061180316009011636514136654753069076696162605263114795356791706639206765412694679029753757207334856393656628427037850619 : Int) * 166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856 * 901778228066 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2))))) + ((q11EdgeS001G006082P07LogUp - q11EdgeS001G006082P07LogDown) / q11EdgeS001G006082P07LogDown)) = N3.frac (-32994955843926738851436130114355794061180316009011636514136654753069076696162605263114795356791706639206765412694679029753757207334856393656628427037850619) (166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G006082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (79359403524644770582996729678276887028924847348702573377943999316736503873491970149025124650348764705721937650476463893551372626923399859021194723328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32994955843926738851436130114355794061180316009011636514136654753069076696162605263114795356791706639206765412694679029753757207334856393656628427037850619 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856) * (79359403524644770582996729678276887028924847348702573377943999316736503873491970149025124650348764705721937650476463893551372626923399859021194723328000000000000000000000 : Int) = (39274525824370890873261667646906063782217670792216556926542198772268878310857075705411431214017679066992848256472232602229915926995973438924928662177602176179361653718729 : Int) * 166428731820515829917672757638257730186483801467026299164702014055092592571301432181968338210728212600134172987572017207289048207297661861146016556416761856 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2))))) + ((q11EdgeS001G006082P07LogUp - q11EdgeS001G006082P07LogDown) / q11EdgeS001G006082P07LogDown)) + ((q11EdgeS001G006082P07LogK : Rat) * L2.hi)) = N3.frac (39274525824370890873261667646906063782217670792216556926542198772268878310857075705411431214017679066992848256472232602229915926995973438924928662177602176179361653718729) (79359403524644770582996729678276887028924847348702573377943999316736503873491970149025124650348764705721937650476463893551372626923399859021194723328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (238078210573934311748990189034830661086774542046107720133831997950209511620475910447075373951046294117165812951429391680654117880770199577063584169984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544142167169 : Int) * 238078210573934311748990189034830661086774542046107720133831997950209511620475910447075373951046294117165812951429391680654117880770199577063584169984000000000000000000000 ≤ (117823577472766429065893620427917555361408805508762473193548999282430736334466252532843998453009705659584304479402523260685173724555508786957421068229486509968406630892453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54913034343553552021780620662735644452656377537547222257105454320405948696025982127706720135397290140199288883187671809082179679399321566303630840700025065633005623574528 rfl
  have hInt115 : (117823577472766429065893620427917555361408805508762473193548999282430736334466252532843998453009705659584304479402523260685173724555508786957421068229486509968406630892453 : Int) * 1099511627776 < ((544142167169 : Int)+1) * 238078210573934311748990189034830661086774542046107720133831997950209511620475910447075373951046294117165812951429391680654117880770199577063584169984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183165176230380759727209568372095016634118164508560497876726543629803562924449928319368653815649003976966524068241719871571938201370878010759953329283974934366994376425471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2))))) + ((q11EdgeS001G006082P07LogK : Rat) * L2.lo))) = N3.frac (544142167169) 1099511627776 := root129_rdn_cert (544142167169 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (79359403524644770582996729678276887028924847348702573377943999316736503873491970149025124650348764705721937650476463893551372626923399859021194723328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544142167171 : Int)-1) * 79359403524644770582996729678276887028924847348702573377943999316736503873491970149025124650348764705721937650476463893551372626923399859021194723328000000000000000000000 < (39274525824370890873261667646906063782217670792216556926542198772268878310857075705411431214017679066992848256472232602229915926995973438924928662177602176179361653718729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65844545771893468673759620110601464516871011770185364145502650745104490060706995902268816486925087282466949707411099352656048757743461101306898797769864416874966447816703 rfl
  have hInt119 : (39274525824370890873261667646906063782217670792216556926542198772268878310857075705411431214017679066992848256472232602229915926995973438924928662177602176179361653718729 : Int) * 1099511627776 ≤ (544142167171 : Int) * 79359403524644770582996729678276887028924847348702573377943999316736503873491970149025124650348764705721937650476463893551372626923399859021194723328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13514857752751301909237109567675422512053835578517209232441348571632013812784974246756308163423677423254987943065364540895323869179938757714295925558135583125033552183296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2))))) + ((q11EdgeS001G006082P07LogUp - q11EdgeS001G006082P07LogDown) / q11EdgeS001G006082P07LogDown)) + ((q11EdgeS001G006082P07LogK : Rat) * L2.hi))) = N3.frac (544142167171) 1099511627776 := root129_rup_cert (544142167171 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G006082P07LogPositive.lo = N3.frac (544142167169) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G006082P07LogPositive.hi = N3.frac (544142167171) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544142167169 : Int) * 1099511627776 = (544142167169 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2))))) + ((q11EdgeS001G006082P07LogK : Rat) * L2.lo))) = q11EdgeS001G006082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544142167171 : Int) * 1099511627776 = (544142167171 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G006082P07LogY * q11EdgeS001G006082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G006082P07LogY) * q11EdgeS001G006082P07LogP6) / ((1 : Rat) - (q11EdgeS001G006082P07LogY ^ 2))))) + ((q11EdgeS001G006082P07LogUp - q11EdgeS001G006082P07LogDown) / q11EdgeS001G006082P07LogDown)) + ((q11EdgeS001G006082P07LogK : Rat) * L2.hi))) = q11EdgeS001G006082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G006082P07LogValue : QI := ⟨((544142167169 : Rat) / 1099511627776), ((544142167171 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G006082P07LogValue_exact : logI q11EdgeS001G006082P07LogArgument = q11EdgeS001G006082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G006082P07LogArgument q11EdgeS001G006082P07LogK q11EdgeS001G006082P07LogPositive q11EdgeS001G006082P07LogValue q11EdgeS001G006082P07LogK_exact q11EdgeS001G006082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P07LogArgument = N3.frac (642384458914319923851410079003747937837289) (391620223296465260074460523588341062890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391620223296465260074460523588341062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391620223296465260074460523588341062890624 rfl
  have hInt7 : (0 : Int) * 391620223296465260074460523588341062890625 < (642384458914319923851410079003747937837289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642384458914319923851410079003747937837288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G006082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P07LogPositive.lo = N3.frac (544142167169) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G006082P07LogPositive.hi = N3.frac (544142167171) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G006082P07LogValue.lo = N3.frac (544142167169) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G006082P07LogValue.hi = N3.frac (544142167171) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544142167169 : Int) * 1099511627776 = (544142167169 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G006082P07LogPositive.lo = q11EdgeS001G006082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544142167171 : Int) * 1099511627776 = (544142167171 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G006082P07LogPositive.hi = q11EdgeS001G006082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G006082P07AtanMagnitude : Rat := ((799860358859245949267 : Rat) / 51067261918750000000)
def q11EdgeS001G006082P07AtanReduced : Rat := ((51067261918750000000 : Rat) / 799860358859245949267)
def q11EdgeS001G006082P07AtanRatio : Rat := ((51067261918750000000 : Rat) / 799860358859245949267)
def q11EdgeS001G006082P07AtanDown : Rat := ((70198563607 : Rat) / 1099511627776)
def q11EdgeS001G006082P07AtanUp : Rat := ((8774820451 : Rat) / 137438953472)
def q11EdgeS001G006082P07AtanIndex : Nat := 0
theorem q11EdgeS001G006082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G006082P07AtanArgument = q11EdgeS001G006082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G006082P07AtanArgument = N3.frac (799860358859245949267) (51067261918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51067261918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51067261918749999999 rfl
  have hInt5 : (0 : Int) * 51067261918750000000 ≤ (799860358859245949267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799860358859245949267 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G006082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G006082P07AtanMagnitude = N3.frac (799860358859245949267) (51067261918750000000) := rfl
  have hInt8 : (51067261918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51067261918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799860358859245949267 : Int) * 51067261918750000000 = (799860358859245949267 : Int) * 51067261918750000000 := rfl
  have hBridge11 : q11EdgeS001G006082P07AtanArgument = q11EdgeS001G006082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G006082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G006082P07AtanMagnitude = q11EdgeS001G006082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G006082P07AtanMagnitude = N3.frac (799860358859245949267) (51067261918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51067261918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51067261918749999999 rfl
  have hInt5 : (1 : Int) * 51067261918750000000 < (799860358859245949267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748793096940495949266 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G006082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51067261918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51067261918750000000 * (799860358859245949267 : Int) = (51067261918750000000 : Int) * 1 * (799860358859245949267 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G006082P07AtanMagnitude) = N3.frac (51067261918750000000) (799860358859245949267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G006082P07AtanReduced = N3.frac (51067261918750000000) (799860358859245949267) := rfl
  have hInt14 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51067261918750000000 : Int) * 799860358859245949267 = (51067261918750000000 : Int) * 799860358859245949267 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G006082P07AtanMagnitude) = q11EdgeS001G006082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G006082P07AtanIndex_exact : atIdx q11EdgeS001G006082P07AtanReduced = q11EdgeS001G006082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G006082P07AtanReduced = N3.frac (51067261918750000000) (799860358859245949267) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (799860358859245949267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799860358859245949266 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (51067261918750000000 : Int) * 8 < (1 : Int) * 799860358859245949267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391322263509245949266 rfl
  have hBridge13 : q11EdgeS001G006082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G006082P07AtanIndex]
theorem q11EdgeS001G006082P07AtanRatio_exact : (q11EdgeS001G006082P07AtanReduced - (q11EdgeS001G006082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G006082P07AtanReduced * ((q11EdgeS001G006082P07AtanIndex : Rat) / 4)) = q11EdgeS001G006082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G006082P07AtanReduced = N3.frac (51067261918750000000) (799860358859245949267) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G006082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G006082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G006082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G006082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51067261918750000000 : Int) * 1 - (0 : Int) * 799860358859245949267) * (799860358859245949267 : Int) = (51067261918750000000 : Int) * 799860358859245949267 * 1 := rfl
  have hBridge16 : (q11EdgeS001G006082P07AtanReduced - ((q11EdgeS001G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (51067261918750000000) (799860358859245949267) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51067261918750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 799860358859245949267 * 1 := rfl
  have hBridge22 : (q11EdgeS001G006082P07AtanReduced * ((q11EdgeS001G006082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G006082P07AtanReduced * ((q11EdgeS001G006082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (51067261918750000000 : Int) * 1 * (799860358859245949267 : Int) = (51067261918750000000 : Int) * 799860358859245949267 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P07AtanReduced - ((q11EdgeS001G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P07AtanReduced * ((q11EdgeS001G006082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (51067261918750000000) (799860358859245949267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G006082P07AtanRatio = N3.frac (51067261918750000000) (799860358859245949267) := rfl
  have hInt35 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (799860358859245949267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (51067261918750000000 : Int) * 799860358859245949267 = (51067261918750000000 : Int) * 799860358859245949267 := rfl
  have hBridge38 : ((q11EdgeS001G006082P07AtanReduced - ((q11EdgeS001G006082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G006082P07AtanReduced * ((q11EdgeS001G006082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G006082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G006082P07AtanDown_exact : rdn q11EdgeS001G006082P07AtanRatio = q11EdgeS001G006082P07AtanDown := by
  have hBridge1 : q11EdgeS001G006082P07AtanRatio = N3.frac (51067261918750000000) (799860358859245949267) := rfl
  have hInt2 : 0 < (799860358859245949267 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70198563607 : Int) * 799860358859245949267 ≤ (51067261918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249526825523405473931 rfl
  have hInt4 : (51067261918750000000 : Int) * 1099511627776 < ((70198563607 : Int)+1) * 799860358859245949267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550333533335840475335 rfl
  have hBridge5 : (rdn q11EdgeS001G006082P07AtanRatio) = N3.frac (70198563607) 1099511627776 := root129_rdn_cert (70198563607 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70198563607 : Int) * 1099511627776 = (70198563607 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G006082P07AtanRatio) = q11EdgeS001G006082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G006082P07AtanUp_exact : rup q11EdgeS001G006082P07AtanRatio = q11EdgeS001G006082P07AtanUp := by
  have hBridge1 : q11EdgeS001G006082P07AtanRatio = N3.frac (51067261918750000000) (799860358859245949267) := rfl
  have hInt2 : 0 < (799860358859245949267 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70198563608 : Int)-1) * 799860358859245949267 < (51067261918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249526825523405473930 rfl
  have hInt4 : (51067261918750000000 : Int) * 1099511627776 ≤ (70198563608 : Int) * 799860358859245949267 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 550333533335840475336 rfl
  have hBridge5 : (rup q11EdgeS001G006082P07AtanRatio) = N3.frac (70198563608) 1099511627776 := root129_rup_cert (70198563608 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G006082P07AtanUp = N3.frac (8774820451) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70198563608 : Int) * 137438953472 = (8774820451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G006082P07AtanRatio) = q11EdgeS001G006082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G006082P07AtanH0 : Rat := ((8935368177102981236281019090801726217186044258967199081991077020169477910113051698939025635133106481731411479556120316738133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G006082P07AtanH1 : Rat := ((2461048770250301307212657587561195637323119461824663932183998562144121897744536756965954668591579643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G006082P07AtanH2 : Rat := ((1220871268987982736781292179658854477972877116248422319332614226853263980213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G006082P07AtanH3 : Rat := ((144231472855351912133718971017077949815963114532639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G006082P07AtanH4 : Rat := ((13253833470768546698113895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G006082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G006082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G006082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G006082P07AtanP1 : Rat := ((4927838332486024850449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G006082P07AtanP2 : Rat := ((24283590631118646000930519377389972815501601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G006082P07AtanP3 : Rat := ((119665608762424964308178098504748709747902611344775873094945068849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G006082P07AtanP4 : Rat := ((589692773939753279994218032143038998996684226959234690556299050206875399733205233563201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G006082P07AtanP5 : Rat := ((2905910655810332214043160909605222728883789678973242621962228078161751163244828681842663000562710881414727249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G006082P07AtanP6 : Rat := ((14319857920481758397924689260035937889513303537905398946264992544903954023098850071105326772796270337865396485932726452741350184801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G006082P07AtanH6_exact : hsum (-q11EdgeS001G006082P07AtanDown ^ 2) 6 0 = q11EdgeS001G006082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge8 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (-4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G006082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G006082P07AtanH5_exact : hsum (-q11EdgeS001G006082P07AtanDown ^ 2) 5 1 = q11EdgeS001G006082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge8 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (-4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4927838332486024850449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH6)) = q11EdgeS001G006082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P07AtanDown ^ 2) 5 0 q11EdgeS001G006082P07AtanH6 q11EdgeS001G006082P07AtanH5 q11EdgeS001G006082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6314bf5db5679c71 : q11EdgeS001G006082P07AtanH4 = N3.frac (13253833470768546698113895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanH4_exact : hsum (-q11EdgeS001G006082P07AtanDown ^ 2) 4 2 = q11EdgeS001G006082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge8 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (-4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P07AtanH4 = N3.frac (13253833470768546698113895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6314bf5db5679c71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4927838332486024850449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4927838332486024850449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH5) = N3.frac (-4927838332486024850449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4927838332486024850449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13253833470768546698113895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH5)) = N3.frac (13253833470768546698113895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13253833470768546698113895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13253833470768546698113895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH5)) = q11EdgeS001G006082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P07AtanDown ^ 2) 4 1 q11EdgeS001G006082P07AtanH5 q11EdgeS001G006082P07AtanH4 q11EdgeS001G006082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b95b9be7800e2fb5 : q11EdgeS001G006082P07AtanH3 = N3.frac (144231472855351912133718971017077949815963114532639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanH3_exact : hsum (-q11EdgeS001G006082P07AtanDown ^ 2) 3 3 = q11EdgeS001G006082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge8 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (-4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P07AtanH3 = N3.frac (144231472855351912133718971017077949815963114532639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b95b9be7800e2fb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P07AtanH4 = N3.frac (13253833470768546698113895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6314bf5db5679c71
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4927838332486024850449 : Int) * (13253833470768546698113895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-65312748629639538349403917404867018567743888855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH4) = N3.frac (-65312748629639538349403917404867018567743888855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-65312748629639538349403917404867018567743888855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144231472855351912133718971017077949815963114532639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH4)) = N3.frac (144231472855351912133718971017077949815963114532639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144231472855351912133718971017077949815963114532639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144231472855351912133718971017077949815963114532639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH4)) = q11EdgeS001G006082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P07AtanDown ^ 2) 3 2 q11EdgeS001G006082P07AtanH4 q11EdgeS001G006082P07AtanH3 q11EdgeS001G006082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fcf38b2a395dbdc4 : q11EdgeS001G006082P07AtanH2 = N3.frac (1220871268987982736781292179658854477972877116248422319332614226853263980213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanH2_exact : hsum (-q11EdgeS001G006082P07AtanDown ^ 2) 2 4 = q11EdgeS001G006082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge8 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (-4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P07AtanH2 = N3.frac (1220871268987982736781292179658854477972877116248422319332614226853263980213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fcf38b2a395dbdc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P07AtanH3 = N3.frac (144231472855351912133718971017077949815963114532639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b95b9be7800e2fb5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4927838332486024850449 : Int) * (144231472855351912133718971017077949815963114532639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-710749380687520723986597671197610699113844857276323729131774128504304911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH3) = N3.frac (-710749380687520723986597671197610699113844857276323729131774128504304911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-710749380687520723986597671197610699113844857276323729131774128504304911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220871268987982736781292179658854477972877116248422319332614226853263980213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH3)) = N3.frac (1220871268987982736781292179658854477972877116248422319332614226853263980213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220871268987982736781292179658854477972877116248422319332614226853263980213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220871268987982736781292179658854477972877116248422319332614226853263980213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH3)) = q11EdgeS001G006082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P07AtanDown ^ 2) 2 3 q11EdgeS001G006082P07AtanH3 q11EdgeS001G006082P07AtanH2 q11EdgeS001G006082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ddf1986844e23f0a : q11EdgeS001G006082P07AtanH1 = N3.frac (2461048770250301307212657587561195637323119461824663932183998562144121897744536756965954668591579643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanH1_exact : hsum (-q11EdgeS001G006082P07AtanDown ^ 2) 1 5 = q11EdgeS001G006082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge8 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (-4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P07AtanH1 = N3.frac (2461048770250301307212657587561195637323119461824663932183998562144121897744536756965954668591579643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ddf1986844e23f0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P07AtanH2 = N3.frac (1220871268987982736781292179658854477972877116248422319332614226853263980213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fcf38b2a395dbdc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4927838332486024850449 : Int) * (1220871268987982736781292179658854477972877116248422319332614226853263980213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6016256238349837953592483064637055043004261497270017104834494890541885532103078310566541820165637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH2) = N3.frac (-6016256238349837953592483064637055043004261497270017104834494890541885532103078310566541820165637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6016256238349837953592483064637055043004261497270017104834494890541885532103078310566541820165637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461048770250301307212657587561195637323119461824663932183998562144121897744536756965954668591579643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH2)) = N3.frac (2461048770250301307212657587561195637323119461824663932183998562144121897744536756965954668591579643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461048770250301307212657587561195637323119461824663932183998562144121897744536756965954668591579643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461048770250301307212657587561195637323119461824663932183998562144121897744536756965954668591579643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH2)) = q11EdgeS001G006082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P07AtanDown ^ 2) 1 4 q11EdgeS001G006082P07AtanH2 q11EdgeS001G006082P07AtanH1 q11EdgeS001G006082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b2a31f393337731c : q11EdgeS001G006082P07AtanH0 = N3.frac (8935368177102981236281019090801726217186044258967199081991077020169477910113051698939025635133106481731411479556120316738133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanH0_exact : hsum (-q11EdgeS001G006082P07AtanDown ^ 2) 0 6 = q11EdgeS001G006082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge8 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (-4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G006082P07AtanH0 = N3.frac (8935368177102981236281019090801726217186044258967199081991077020169477910113051698939025635133106481731411479556120316738133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2a31f393337731c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G006082P07AtanH1 = N3.frac (2461048770250301307212657587561195637323119461824663932183998562144121897744536756965954668591579643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ddf1986844e23f0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4927838332486024850449 : Int) * (2461048770250301307212657587561195637323119461824663932183998562144121897744536756965954668591579643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-12127650468157026876740840188709927366386313186060389967157650243866100175303040452695513982571104193993011329449747809707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH1) = N3.frac (-12127650468157026876740840188709927366386313186060389967157650243866100175303040452695513982571104193993011329449747809707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-12127650468157026876740840188709927366386313186060389967157650243866100175303040452695513982571104193993011329449747809707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935368177102981236281019090801726217186044258967199081991077020169477910113051698939025635133106481731411479556120316738133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH1)) = N3.frac (8935368177102981236281019090801726217186044258967199081991077020169477910113051698939025635133106481731411479556120316738133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935368177102981236281019090801726217186044258967199081991077020169477910113051698939025635133106481731411479556120316738133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935368177102981236281019090801726217186044258967199081991077020169477910113051698939025635133106481731411479556120316738133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G006082P07AtanDown ^ 2)) * q11EdgeS001G006082P07AtanH1)) = q11EdgeS001G006082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G006082P07AtanDown ^ 2) 0 5 q11EdgeS001G006082P07AtanH1 q11EdgeS001G006082P07AtanH0 q11EdgeS001G006082P07AtanH1_exact hBridge33
theorem q11EdgeS001G006082P07AtanP0_exact : (q11EdgeS001G006082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G006082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G006082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G006082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fece69eff93dc7c8 : q11EdgeS001G006082P07AtanP1 = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanP1_exact : (q11EdgeS001G006082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G006082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G006082P07AtanP1 = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fece69eff93dc7c8
  have hBridge2 : q11EdgeS001G006082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge10 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4927838332486024850449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P07AtanP0 * (q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4927838332486024850449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4927838332486024850449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P07AtanP0 * (q11EdgeS001G006082P07AtanDown ^ 2)) = q11EdgeS001G006082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07AtanDown ^ 2) 0 q11EdgeS001G006082P07AtanP0 q11EdgeS001G006082P07AtanP1 q11EdgeS001G006082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15d4552cc06c8ddd : q11EdgeS001G006082P07AtanP2 = N3.frac (24283590631118646000930519377389972815501601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanP2_exact : (q11EdgeS001G006082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G006082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G006082P07AtanP2 = N3.frac (24283590631118646000930519377389972815501601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15d4552cc06c8ddd
  have hBridge2 : q11EdgeS001G006082P07AtanP1 = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fece69eff93dc7c8
  have hBridge3 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge10 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4927838332486024850449 : Int) * (4927838332486024850449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24283590631118646000930519377389972815501601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P07AtanP1 * (q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (24283590631118646000930519377389972815501601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24283590631118646000930519377389972815501601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24283590631118646000930519377389972815501601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P07AtanP1 * (q11EdgeS001G006082P07AtanDown ^ 2)) = q11EdgeS001G006082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07AtanDown ^ 2) 1 q11EdgeS001G006082P07AtanP1 q11EdgeS001G006082P07AtanP2 q11EdgeS001G006082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ebf819e7797519ee : q11EdgeS001G006082P07AtanP3 = N3.frac (119665608762424964308178098504748709747902611344775873094945068849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanP3_exact : (q11EdgeS001G006082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G006082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G006082P07AtanP3 = N3.frac (119665608762424964308178098504748709747902611344775873094945068849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebf819e7797519ee
  have hBridge2 : q11EdgeS001G006082P07AtanP2 = N3.frac (24283590631118646000930519377389972815501601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15d4552cc06c8ddd
  have hBridge3 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge10 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24283590631118646000930519377389972815501601 : Int) * (4927838332486024850449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (119665608762424964308178098504748709747902611344775873094945068849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P07AtanP2 * (q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (119665608762424964308178098504748709747902611344775873094945068849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119665608762424964308178098504748709747902611344775873094945068849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (119665608762424964308178098504748709747902611344775873094945068849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P07AtanP2 * (q11EdgeS001G006082P07AtanDown ^ 2)) = q11EdgeS001G006082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07AtanDown ^ 2) 2 q11EdgeS001G006082P07AtanP2 q11EdgeS001G006082P07AtanP3 q11EdgeS001G006082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c98da5355d4d3006 : q11EdgeS001G006082P07AtanP4 = N3.frac (589692773939753279994218032143038998996684226959234690556299050206875399733205233563201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanP4_exact : (q11EdgeS001G006082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G006082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G006082P07AtanP4 = N3.frac (589692773939753279994218032143038998996684226959234690556299050206875399733205233563201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c98da5355d4d3006
  have hBridge2 : q11EdgeS001G006082P07AtanP3 = N3.frac (119665608762424964308178098504748709747902611344775873094945068849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebf819e7797519ee
  have hBridge3 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge10 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119665608762424964308178098504748709747902611344775873094945068849 : Int) * (4927838332486024850449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (589692773939753279994218032143038998996684226959234690556299050206875399733205233563201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P07AtanP3 * (q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (589692773939753279994218032143038998996684226959234690556299050206875399733205233563201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (589692773939753279994218032143038998996684226959234690556299050206875399733205233563201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (589692773939753279994218032143038998996684226959234690556299050206875399733205233563201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P07AtanP3 * (q11EdgeS001G006082P07AtanDown ^ 2)) = q11EdgeS001G006082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07AtanDown ^ 2) 3 q11EdgeS001G006082P07AtanP3 q11EdgeS001G006082P07AtanP4 q11EdgeS001G006082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b1d924d9a36c2b42 : q11EdgeS001G006082P07AtanP5 = N3.frac (2905910655810332214043160909605222728883789678973242621962228078161751163244828681842663000562710881414727249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanP5_exact : (q11EdgeS001G006082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G006082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G006082P07AtanP5 = N3.frac (2905910655810332214043160909605222728883789678973242621962228078161751163244828681842663000562710881414727249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1d924d9a36c2b42
  have hBridge2 : q11EdgeS001G006082P07AtanP4 = N3.frac (589692773939753279994218032143038998996684226959234690556299050206875399733205233563201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c98da5355d4d3006
  have hBridge3 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge10 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (589692773939753279994218032143038998996684226959234690556299050206875399733205233563201 : Int) * (4927838332486024850449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2905910655810332214043160909605222728883789678973242621962228078161751163244828681842663000562710881414727249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P07AtanP4 * (q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (2905910655810332214043160909605222728883789678973242621962228078161751163244828681842663000562710881414727249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2905910655810332214043160909605222728883789678973242621962228078161751163244828681842663000562710881414727249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2905910655810332214043160909605222728883789678973242621962228078161751163244828681842663000562710881414727249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P07AtanP4 * (q11EdgeS001G006082P07AtanDown ^ 2)) = q11EdgeS001G006082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07AtanDown ^ 2) 4 q11EdgeS001G006082P07AtanP4 q11EdgeS001G006082P07AtanP5 q11EdgeS001G006082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4fbcdc81001b8577 : q11EdgeS001G006082P07AtanP6 = N3.frac (14319857920481758397924689260035937889513303537905398946264992544903954023098850071105326772796270337865396485932726452741350184801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanP6_exact : (q11EdgeS001G006082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G006082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G006082P07AtanP6 = N3.frac (14319857920481758397924689260035937889513303537905398946264992544903954023098850071105326772796270337865396485932726452741350184801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4fbcdc81001b8577
  have hBridge2 : q11EdgeS001G006082P07AtanP5 = N3.frac (2905910655810332214043160909605222728883789678973242621962228078161751163244828681842663000562710881414727249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1d924d9a36c2b42
  have hBridge3 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70198563607 : Int) * (70198563607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4927838332486024850449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G006082P07AtanDown ^ 2) = (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanDown) := pow_two q11EdgeS001G006082P07AtanDown
  have hBridge10 : (q11EdgeS001G006082P07AtanDown ^ 2) = N3.frac (4927838332486024850449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2905910655810332214043160909605222728883789678973242621962228078161751163244828681842663000562710881414727249 : Int) * (4927838332486024850449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14319857920481758397924689260035937889513303537905398946264992544903954023098850071105326772796270337865396485932726452741350184801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G006082P07AtanP5 * (q11EdgeS001G006082P07AtanDown ^ 2)) = N3.frac (14319857920481758397924689260035937889513303537905398946264992544903954023098850071105326772796270337865396485932726452741350184801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14319857920481758397924689260035937889513303537905398946264992544903954023098850071105326772796270337865396485932726452741350184801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14319857920481758397924689260035937889513303537905398946264992544903954023098850071105326772796270337865396485932726452741350184801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G006082P07AtanP5 * (q11EdgeS001G006082P07AtanDown ^ 2)) = q11EdgeS001G006082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G006082P07AtanDown ^ 2) 5 q11EdgeS001G006082P07AtanP5 q11EdgeS001G006082P07AtanP6 q11EdgeS001G006082P07AtanP5_exact hBridge19
def q11EdgeS001G006082P07AtanSeries : QI := ⟨((9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273 : Rat) / (45045 * 2 ^ 520)), ((9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G006082P07AtanShifted : QI := ⟨((9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273 : Rat) / (45045 * 2 ^ 520)), ((9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G006082P07AtanPositive : QI := ⟨((4444250388713635793220465695232464122964518323842731951385804411471936031179151565675544324767760174347267268541217585275792047303090611848328036946841088678575237883196780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4444250388716318023797741990329136078924007251440404678290098736140730724341157348282858211114850577109401128977121038544107480591908101452468732055401034211827448362187968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G006082P07AtanValue : QI := ⟨((1657005411387 : Rat) / 1099511627776), ((1657005411389 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1e34c06b695f602f : q11EdgeS001G006082P07AtanSeries.lo = N3.frac (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49aa5c11a708105c : q11EdgeS001G006082P07AtanSeries.hi = N3.frac (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanSeries_exact : atser q11EdgeS001G006082P07AtanRatio = q11EdgeS001G006082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G006082P07AtanRatio q11EdgeS001G006082P07AtanDown q11EdgeS001G006082P07AtanUp q11EdgeS001G006082P07AtanH0 q11EdgeS001G006082P07AtanP6 q11EdgeS001G006082P07AtanSeries
    q11EdgeS001G006082P07AtanDown_exact q11EdgeS001G006082P07AtanUp_exact q11EdgeS001G006082P07AtanH0_exact q11EdgeS001G006082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P07AtanDown = N3.frac (70198563607) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G006082P07AtanUp = N3.frac (8774820451) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G006082P07AtanH0 = N3.frac (8935368177102981236281019090801726217186044258967199081991077020169477910113051698939025635133106481731411479556120316738133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2a31f393337731c
  have hBridge7 : q11EdgeS001G006082P07AtanP6 = N3.frac (14319857920481758397924689260035937889513303537905398946264992544903954023098850071105326772796270337865396485932726452741350184801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4fbcdc81001b8577
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70198563607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70198563607 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G006082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (70198563607 : Int) * (8935368177102981236281019090801726217186044258967199081991077020169477910113051698939025635133106481731411479556120316738133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (627250011332327269304400614772426286482534024465826104883782628406803116993052488248850605462494949269326472237510292180686816162925731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanH0) = N3.frac (627250011332327269304400614772426286482534024465826104883782628406803116993052488248850605462494949269326472237510292180686816162925731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70198563607 : Int) * (14319857920481758397924689260035937889513303537905398946264992544903954023098850071105326772796270337865396485932726452741350184801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1005233457074141464979922715816342549042900976678350283478093854240821020196308173965043754256659020565011415822022778615695150466814203137207 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanP6) = N3.frac (1005233457074141464979922715816342549042900976678350283478093854240821020196308173965043754256659020565011415822022778615695150466814203137207) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1005233457074141464979922715816342549042900976678350283478093854240821020196308173965043754256659020565011415822022778615695150466814203137207 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1005233457074141464979922715816342549042900976678350283478093854240821020196308173965043754256659020565011415822022778615695150466814203137207 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanP6) / (13 : Rat)) = N3.frac (1005233457074141464979922715816342549042900976678350283478093854240821020196308173965043754256659020565011415822022778615695150466814203137207) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((627250011332327269304400614772426286482534024465826104883782628406803116993052488248850605462494949269326472237510292180686816162925731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1005233457074141464979922715816342549042900976678350283478093854240821020196308173965043754256659020565011415822022778615695150466814203137207 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanH0) - ((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanP6) / (13 : Rat))) = N3.frac (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((627250011332327269304400614772426286482534024465826104883782628406803116993052488248850605462494949269326472237510292180686816162925731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1005233457074141464979922715816342549042900976678350283478093854240821020196308173965043754256659020565011415822022778615695150466814203137207 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9857883542691852849387219807059481466434197949686567687484986456060371533931950724392101265411306977494435230240565124223195247326437892197897923772317525612783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanH0) + ((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanP6) / (13 : Rat))) = N3.frac (9857883542691852849387219807059481466434197949686567687484986456060371533931950724392101265411306977494435230240565124223195247326437892197897923772317525612783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8774820451 : Int) * 1099511627776 - (70198563607 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G006082P07AtanUp - q11EdgeS001G006082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9857883542691852849387219807059481466434197949686567687484986456060371533931950724392101265411306977494435230240565124223195247326437892197897923772317525612783 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanH0) + ((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P07AtanUp - q11EdgeS001G006082P07AtanDown)) = N3.frac (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G006082P07AtanSeries.lo = N3.frac (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e34c06b695f602f
  have hBridge52 : q11EdgeS001G006082P07AtanSeries.hi = N3.frac (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49aa5c11a708105c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanH0) - ((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanP6) / (13 : Rat))) = q11EdgeS001G006082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanH0) + ((q11EdgeS001G006082P07AtanDown * q11EdgeS001G006082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G006082P07AtanUp - q11EdgeS001G006082P07AtanDown)) = q11EdgeS001G006082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f46899c2a5cdeac6 : q11EdgeS001G006082P07AtanShifted.lo = N3.frac (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25f723193ccf3337 : q11EdgeS001G006082P07AtanShifted.hi = N3.frac (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanShifted_exact : atanS q11EdgeS001G006082P07AtanReduced = q11EdgeS001G006082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G006082P07AtanReduced q11EdgeS001G006082P07AtanRatio q11EdgeS001G006082P07AtanIndex q11EdgeS001G006082P07AtanSeries q11EdgeS001G006082P07AtanShifted
    q11EdgeS001G006082P07AtanIndex_exact q11EdgeS001G006082P07AtanRatio_exact q11EdgeS001G006082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P07AtanSeries.lo = N3.frac (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e34c06b695f602f
  have hBridge5 : q11EdgeS001G006082P07AtanSeries.hi = N3.frac (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49aa5c11a708105c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G006082P07AtanSeries.lo) = N3.frac (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G006082P07AtanSeries.hi) = N3.frac (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G006082P07AtanShifted.lo = N3.frac (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f46899c2a5cdeac6
  have hBridge17 : q11EdgeS001G006082P07AtanShifted.hi = N3.frac (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25f723193ccf3337
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G006082P07AtanSeries.lo) = q11EdgeS001G006082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G006082P07AtanSeries.hi) = q11EdgeS001G006082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G006082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bf4d76619e496fd4 : q11EdgeS001G006082P07AtanPositive.lo = N3.frac (4444250388713635793220465695232464122964518323842731951385804411471936031179151565675544324767760174347267268541217585275792047303090611848328036946841088678575237883196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a215e05eab346506 : q11EdgeS001G006082P07AtanPositive.hi = N3.frac (4444250388716318023797741990329136078924007251440404678290098736140730724341157348282858211114850577109401128977121038544107480591908101452468732055401034211827448362187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G006082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G006082P07AtanPositive_exact : atanP q11EdgeS001G006082P07AtanMagnitude = q11EdgeS001G006082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G006082P07AtanMagnitude q11EdgeS001G006082P07AtanReduced q11EdgeS001G006082P07AtanShifted q11EdgeS001G006082P07AtanPositive
    q11EdgeS001G006082P07AtanReduced_exact q11EdgeS001G006082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P07AtanMagnitude = N3.frac (799860358859245949267) (51067261918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51067261918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51067261918749999999 rfl
  have hInt7 : (1 : Int) * 51067261918750000000 < (799860358859245949267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748793096940495949266 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G006082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G006082P07AtanShifted.lo = N3.frac (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f46899c2a5cdeac6
  have hBridge24 : q11EdgeS001G006082P07AtanShifted.hi = N3.frac (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25f723193ccf3337
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9857883542832472012836203677122065513650231125929013290821330081550822259178275594367237607769626165906930226081459528335559008654763346262371464583939366590703 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4444250388713635793220465695232464122964518323842731951385804411471936031179151565675544324767760174347267268541217585275792047303090611848328036946841088678575237883196780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P07AtanShifted.hi) = N3.frac (4444250388713635793220465695232464122964518323842731951385804411471936031179151565675544324767760174347267268541217585275792047303090611848328036946841088678575237883196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9857883542691845883119362283259129155569777342432702820181218075092907030741540835502431304995661399741218231593552608694083600708582085430505188749889784768273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4444250388716318023797741990329136078924007251440404678290098736140730724341157348282858211114850577109401128977121038544107480591908101452468732055401034211827448362187968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P07AtanShifted.lo) = N3.frac (4444250388716318023797741990329136078924007251440404678290098736140730724341157348282858211114850577109401128977121038544107480591908101452468732055401034211827448362187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G006082P07AtanPositive.lo = N3.frac (4444250388713635793220465695232464122964518323842731951385804411471936031179151565675544324767760174347267268541217585275792047303090611848328036946841088678575237883196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf4d76619e496fd4
  have hBridge46 : q11EdgeS001G006082P07AtanPositive.hi = N3.frac (4444250388716318023797741990329136078924007251440404678290098736140730724341157348282858211114850577109401128977121038544107480591908101452468732055401034211827448362187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a215e05eab346506
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4444250388713635793220465695232464122964518323842731951385804411471936031179151565675544324767760174347267268541217585275792047303090611848328036946841088678575237883196780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4444250388713635793220465695232464122964518323842731951385804411471936031179151565675544324767760174347267268541217585275792047303090611848328036946841088678575237883196780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G006082P07AtanShifted.hi) = q11EdgeS001G006082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4444250388716318023797741990329136078924007251440404678290098736140730724341157348282858211114850577109401128977121038544107480591908101452468732055401034211827448362187968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4444250388716318023797741990329136078924007251440404678290098736140730724341157348282858211114850577109401128977121038544107480591908101452468732055401034211827448362187968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G006082P07AtanShifted.lo) = q11EdgeS001G006082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G006082P07AtanValue_exact : atanI q11EdgeS001G006082P07AtanArgument = q11EdgeS001G006082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G006082P07AtanArgument q11EdgeS001G006082P07AtanMagnitude q11EdgeS001G006082P07AtanPositive q11EdgeS001G006082P07AtanValue
    q11EdgeS001G006082P07AtanMagnitude_exact q11EdgeS001G006082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P07AtanArgument = N3.frac (799860358859245949267) (51067261918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51067261918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51067261918749999999 rfl
  have hInt7 : (0 : Int) * 51067261918750000000 ≤ (799860358859245949267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799860358859245949267 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G006082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G006082P07AtanPositive.lo = N3.frac (4444250388713635793220465695232464122964518323842731951385804411471936031179151565675544324767760174347267268541217585275792047303090611848328036946841088678575237883196780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf4d76619e496fd4
  have hBridge10 : q11EdgeS001G006082P07AtanPositive.hi = N3.frac (4444250388716318023797741990329136078924007251440404678290098736140730724341157348282858211114850577109401128977121038544107480591908101452468732055401034211827448362187968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a215e05eab346506
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1657005411387 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4444250388713635793220465695232464122964518323842731951385804411471936031179151565675544324767760174347267268541217585275792047303090611848328036946841088678575237883196780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2310157115960207579279885561564474686116170010286069149142440130336200864643263749563835364627869013854118154335063936183332636419969582333544870156601800640112748749737951232 rfl
  have hInt13 : (4444250388713635793220465695232464122964518323842731951385804411471936031179151565675544324767760174347267268541217585275792047303090611848328036946841088678575237883196780557 : Int) * 1099511627776 < ((1657005411387 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 638840482693426631414997036307509390115802808994127919703057063181606072537707556930502661548538041323115659395454931788871190002218568268198800348667037759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G006082P07AtanPositive.lo) = N3.frac (1657005411387) 1099511627776 := root129_rdn_cert (1657005411387 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1657005411389 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4444250388716318023797741990329136078924007251440404678290098736140730724341157348282858211114850577109401128977121038544107480591908101452468732055401034211827448362187968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2310303225398192746825312540999945305849946378867234361482028087325828439154773023527528600872709381763895156829594409021583942824474980268667944191371241145878453218101428223 rfl
  have hInt17 : (4444250388716318023797741990329136078924007251440404678290098736140730724341157348282858211114850577109401128977121038544107480591908101452468732055401034211827448362187968499 : Int) * 1099511627776 ≤ (1657005411389 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 638694373255441463869570056872038770382026440412962707363469106191978498026198282966809425303697673413338656900924458950619883597713170333075726313897597254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G006082P07AtanPositive.hi) = N3.frac (1657005411389) 1099511627776 := root129_rup_cert (1657005411389 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G006082P07AtanValue.lo = N3.frac (1657005411387) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G006082P07AtanValue.hi = N3.frac (1657005411389) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657005411387 : Int) * 1099511627776 = (1657005411387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G006082P07AtanPositive.lo) = q11EdgeS001G006082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657005411389 : Int) * 1099511627776 = (1657005411389 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G006082P07AtanPositive.hi) = q11EdgeS001G006082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G006082P07 : EV := ⟨⟨((-230593701325 : Rat) / 274877906944), ((-461187402649 : Rat) / 549755813888)⟩, ⟨((544142167169 : Rat) / 2199023255552), ((544142167171 : Rat) / 2199023255552)⟩, ⟨((1657005411387 : Rat) / 1099511627776), ((1657005411389 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G006082P07AtU_exact : edge q11EdgeS001G006082P07U q11EdgeS001G006082Y = q11EdgeS001G006082P07 := by
  refine q11Edge082_exact q11EdgeS001G006082P07U q11EdgeS001G006082Y q11EdgeS001G006082P07LogArgument q11EdgeS001G006082P07AtanArgument q11EdgeS001G006082P07LogValue q11EdgeS001G006082P07AtanValue q11EdgeS001G006082P07
    q11EdgeS001G006082P07LogArgument_exact q11EdgeS001G006082P07AtanArgument_exact q11EdgeS001G006082P07LogValue_exact q11EdgeS001G006082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G006082P07U = N3.frac (799860358859245949267) (625795672161820930625) := rfl
  have hBridge5 : q11EdgeS001G006082Y = N3.frac (81707619070000000) (1001273075458913489) := rfl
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
  have hInt17 : 0 < (625795672161820930625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625795672161820930624 rfl
  have hInt18 : (0 : Int) * 625795672161820930625 ≤ (799860358859245949267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799860358859245949267 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G006082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001273075458913489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001273075458913488 rfl
  have hInt22 : (0 : Int) * 1001273075458913489 ≤ (81707619070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81707619070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G006082P07LogValue.lo = N3.frac (544142167169) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G006082P07LogValue.hi = N3.frac (544142167171) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544142167169 : Int) * (2199023255552 : Int) = (544142167169 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.lo) = N3.frac (544142167169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544142167171 : Int) * (2199023255552 : Int) = (544142167171 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.hi) = N3.frac (544142167171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G006082P07AtanValue.lo = N3.frac (1657005411387) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G006082P07AtanValue.hi = N3.frac (1657005411389) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544142167169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654881088383 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654881088383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625795672161820930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376139236307639560623441838080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (799860358859245949267 : Int) * (-1654881088383 : Int) * (1376139236307639560623441838080000 : Int) = (-1323673781223405892825656961065261 : Int) * 625795672161820930625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1323673781223405892825656961065261) (1376139236307639560623441838080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81707619070000000 : Int) * (1657005411387 : Int) * (8600870226922747253896511488 : Int) = (1057734116801075283985078125 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G006082Y * q11EdgeS001G006082P07AtanValue.lo) = N3.frac (1057734116801075283985078125) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376139236307639560623441838080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376139236307639560623441838080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1323673781223405892825656961065261 : Int) * 8600870226922747253896511488 + (1057734116801075283985078125 : Int) * 1376139236307639560623441838080000) * (1376139236307639560623441838080000 : Int) = (-1154436322535233847388044461065261 : Int) * 1376139236307639560623441838080000 * 8600870226922747253896511488 := rfl
  have hBridge57 : ((q11EdgeS001G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P07AtanValue.lo)) = N3.frac (-1154436322535233847388044461065261) (1376139236307639560623441838080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544142167171 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654881088381 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654881088381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625795672161820930625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376139236307639560623441838080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (799860358859245949267 : Int) * (-1654881088381 : Int) * (1376139236307639560623441838080000 : Int) = (-1323673781221806172107938469166727 : Int) * 625795672161820930625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1323673781221806172107938469166727) (1376139236307639560623441838080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001273075458913489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (81707619070000000 : Int) * (1657005411389 : Int) * (8600870226922747253896511488 : Int) = (1057734116802351965533046875 : Int) * 1001273075458913489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G006082Y * q11EdgeS001G006082P07AtanValue.hi) = N3.frac (1057734116802351965533046875) (8600870226922747253896511488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376139236307639560623441838080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600870226922747253896511488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376139236307639560623441838080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1323673781221806172107938469166727 : Int) * 8600870226922747253896511488 + (1057734116802351965533046875 : Int) * 1376139236307639560623441838080000) * (1376139236307639560623441838080000 : Int) = (-1154436322533429857622650969166727 : Int) * 1376139236307639560623441838080000 * 8600870226922747253896511488 := rfl
  have hBridge77 : ((q11EdgeS001G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P07AtanValue.hi)) = N3.frac (-1154436322533429857622650969166727) (1376139236307639560623441838080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376139236307639560623441838080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-922374805300 : Int) * 1376139236307639560623441838080000 ≤ (-1154436322535233847388044461065261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495411978184780707588348747710464 rfl
  have hInt80 : (-1154436322535233847388044461065261 : Int) * 1099511627776 < ((-922374805300 : Int)+1) * 1376139236307639560623441838080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880727258122858853035093090369535 rfl
  have hBridge81 : (rdn ((q11EdgeS001G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P07AtanValue.lo))) = N3.frac (-922374805300) 1099511627776 := root129_rdn_cert (-922374805300 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376139236307639560623441838080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-922374805298 : Int)-1) * 1376139236307639560623441838080000 < (-1154436322533429857622650969166727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1102780465316183777478693877710847 rfl
  have hInt84 : (-1154436322533429857622650969166727 : Int) * 1099511627776 ≤ (-922374805298 : Int) * 1376139236307639560623441838080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273358770991455783144747960369152 rfl
  have hBridge85 : (rup ((q11EdgeS001G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P07AtanValue.hi))) = N3.frac (-922374805298) 1099511627776 := root129_rup_cert (-922374805298 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G006082P07.g.lo = N3.frac (-230593701325) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-922374805300 : Int) * 274877906944 = (-230593701325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P07AtanValue.lo))) = q11EdgeS001G006082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G006082P07.g.hi = N3.frac (-461187402649) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-922374805298 : Int) * 549755813888 = (-461187402649 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G006082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G006082Y * q11EdgeS001G006082P07AtanValue.hi))) = q11EdgeS001G006082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G006082P07.l.lo = N3.frac (544142167169) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544142167169 : Int) * 2199023255552 = (544142167169 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.lo) = q11EdgeS001G006082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G006082P07.l.hi = N3.frac (544142167171) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544142167171 : Int) * 2199023255552 = (544142167171 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G006082P07LogValue.hi) = q11EdgeS001G006082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G006082P07.a.lo = N3.frac (1657005411387) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657005411387 : Int) * 1099511627776 = (1657005411387 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G006082P07AtanValue.lo = q11EdgeS001G006082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G006082P07.a.hi = N3.frac (1657005411389) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657005411389 : Int) * 1099511627776 = (1657005411389 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G006082P07AtanValue.hi = q11EdgeS001G006082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G006082P07_exact : edge (q11EdgeS001G006082X - pinnedEdge 7) q11EdgeS001G006082Y = q11EdgeS001G006082P07 := by
  rw [q11EdgeS001G006082P07U_exact]
  exact q11EdgeS001G006082P07AtU_exact

end Li2Lean.P0.Q11Data
end
