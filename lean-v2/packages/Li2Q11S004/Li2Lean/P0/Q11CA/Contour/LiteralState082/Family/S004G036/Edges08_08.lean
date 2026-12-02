/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G036.Coordinates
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
def q11EdgeS004G036082P08U : Rat := ((6096127328701843 : Rat) / 13059213144222500)
def q11EdgeS004G036082P08LogArgument : Rat := ((213327250743380233794023591596649 : Rat) / 170543047946233714585129506250000)
def q11EdgeS004G036082P08AtanArgument : Rat := ((6096127328701843 : Rat) / 13272696875000000)
theorem q11EdgeS004G036082P08U_exact : q11EdgeS004G036082X - pinnedEdge 8 = q11EdgeS004G036082P08U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 32 - (40 : Int) * 3264803286055625) * (13059213144222500 : Int) = (6096127328701843 : Int) * 3264803286055625 * 32 := rfl
  have hBridge7 : (q11EdgeS004G036082X - pinnedEdge 8) = N3.frac (6096127328701843) (13059213144222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082P08U = N3.frac (6096127328701843) (13059213144222500) := rfl
  have hInt9 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6096127328701843 : Int) * 13059213144222500 = (6096127328701843 : Int) * 13059213144222500 := rfl
  have hBridge12 : (q11EdgeS004G036082X - pinnedEdge 8) = q11EdgeS004G036082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082P08LogArgument_exact : q11EdgeS004G036082P08U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082P08LogArgument := by
  have hBridge1 : q11EdgeS004G036082P08U = N3.frac (6096127328701843) (13059213144222500) := rfl
  have hInt2 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6096127328701843 : Int) * (6096127328701843 : Int) * (170543047946233714585129506250000 : Int) = (37162768407745468169023591596649 : Int) * 13059213144222500 * 13059213144222500 := rfl
  have hBridge6 : (q11EdgeS004G036082P08U * q11EdgeS004G036082P08U) = N3.frac (37162768407745468169023591596649) (170543047946233714585129506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08U ^ 2) = (q11EdgeS004G036082P08U * q11EdgeS004G036082P08U) := pow_two q11EdgeS004G036082P08U
  have hBridge8 : (q11EdgeS004G036082P08U ^ 2) = N3.frac (37162768407745468169023591596649) (170543047946233714585129506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt10 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309078750000 : Int) * (5309078750000 : Int) * (27286887671397394333620721 : Int) = (28186317173701562500000000 : Int) * 5223685257689 * 5223685257689 := rfl
  have hBridge14 : (q11EdgeS004G036082Y * q11EdgeS004G036082Y) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G036082Y ^ 2) = (q11EdgeS004G036082Y * q11EdgeS004G036082Y) := pow_two q11EdgeS004G036082Y
  have hBridge16 : (q11EdgeS004G036082Y ^ 2) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := hBridge15.trans hBridge14
  have hInt17 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37162768407745468169023591596649 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 170543047946233714585129506250000) * (170543047946233714585129506250000 : Int) = (213327250743380233794023591596649 : Int) * 170543047946233714585129506250000 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082P08U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (213327250743380233794023591596649) (170543047946233714585129506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082P08LogArgument = N3.frac (213327250743380233794023591596649) (170543047946233714585129506250000) := rfl
  have hInt23 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213327250743380233794023591596649 : Int) * 170543047946233714585129506250000 = (213327250743380233794023591596649 : Int) * 170543047946233714585129506250000 := rfl
  have hBridge26 : ((q11EdgeS004G036082P08U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082P08AtanArgument_exact : q11EdgeS004G036082P08U / q11EdgeS004G036082Y = q11EdgeS004G036082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G036082P08U = N3.frac (6096127328701843) (13059213144222500) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6096127328701843 : Int) * 5223685257689 * (13272696875000000 : Int) = (6096127328701843 : Int) * 13059213144222500 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082P08U / q11EdgeS004G036082Y) = N3.frac (6096127328701843) (13272696875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082P08AtanArgument = N3.frac (6096127328701843) (13272696875000000) := rfl
  have hInt10 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6096127328701843 : Int) * 13272696875000000 = (6096127328701843 : Int) * 13272696875000000 := rfl
  have hBridge13 : (q11EdgeS004G036082P08U / q11EdgeS004G036082Y) = q11EdgeS004G036082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082P08LogK : Int := 0
def q11EdgeS004G036082P08LogDown : Rat := ((687673275277 : Rat) / 549755813888)
def q11EdgeS004G036082P08LogUp : Rat := ((1375346550555 : Rat) / 1099511627776)
def q11EdgeS004G036082P08LogY : Rat := ((137917461389 : Rat) / 1237429089165)
theorem q11EdgeS004G036082P08LogK_exact : logRed q11EdgeS004G036082P08LogArgument = q11EdgeS004G036082P08LogK := by
  have hBridge1 : q11EdgeS004G036082P08LogArgument = N3.frac (213327250743380233794023591596649) (170543047946233714585129506250000) := rfl
  have hInt2 : (170543047946233714585129506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12933995543008049939894443805849 : Int) * 213327250743380233794023591596649 + (-16178752189223873025037067838732 : Int) * 170543047946233714585129506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082P08LogArgument.num = (213327250743380233794023591596649 : Int) ∧ q11EdgeS004G036082P08LogArgument.den = (170543047946233714585129506250000 : Nat) := N3.canonical hInt2 (12933995543008049939894443805849) (-16178752189223873025037067838732) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 107 ≤ 213327250743380233794023591596649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (213327250743380233794023591596649 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 213327250743380233794023591596649 = 107 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 107 ≤ 170543047946233714585129506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (170543047946233714585129506250000 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 170543047946233714585129506250000 = 107 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213327250743380233794023591596649 : Int) * 1 * (170543047946233714585129506250000 : Int) = (213327250743380233794023591596649 : Int) * 170543047946233714585129506250000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082P08LogArgument / pow2z (0 : Int)) = N3.frac (213327250743380233794023591596649) (170543047946233714585129506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (170543047946233714585129506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170543047946233714585129506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (213327250743380233794023591596649 : Int) * 3 ≤ (4 : Int) * 170543047946233714585129506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42190439554794156958447250210053 rfl
  have hBridge42 : (q11EdgeS004G036082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (170543047946233714585129506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170543047946233714585129506249999 rfl
  have hInt45 : (2 : Int) * 170543047946233714585129506250000 ≤ (213327250743380233794023591596649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298895656337673272211811762289947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G036082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (107 : Int) - 107 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G036082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 213327250743380233794023591596649 : Int) - (Nat.log2 170543047946233714585129506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G036082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G036082P08LogDown_exact : rdn (q11EdgeS004G036082P08LogArgument / pow2z q11EdgeS004G036082P08LogK) = q11EdgeS004G036082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P08LogArgument = N3.frac (213327250743380233794023591596649) (170543047946233714585129506250000) := rfl
  have hInt10 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213327250743380233794023591596649 : Int) * 1 * (170543047946233714585129506250000 : Int) = (213327250743380233794023591596649 : Int) * 170543047946233714585129506250000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P08LogArgument / pow2z q11EdgeS004G036082P08LogK) = N3.frac (213327250743380233794023591596649) (170543047946233714585129506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (170543047946233714585129506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1375346550554 : Int) * 170543047946233714585129506250000 ≤ (213327250743380233794023591596649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14933504814297892674692854422624 rfl
  have hInt18 : (213327250743380233794023591596649 : Int) * 1099511627776 < ((1375346550554 : Int)+1) * 170543047946233714585129506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155609543131935821910436651827375 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082P08LogArgument / pow2z q11EdgeS004G036082P08LogK)) = N3.frac (1375346550554) 1099511627776 := root129_rdn_cert (1375346550554 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P08LogDown = N3.frac (687673275277) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375346550554 : Int) * 549755813888 = (687673275277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082P08LogArgument / pow2z q11EdgeS004G036082P08LogK)) = q11EdgeS004G036082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P08LogUp_exact : rup (q11EdgeS004G036082P08LogArgument / pow2z q11EdgeS004G036082P08LogK) = q11EdgeS004G036082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G036082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P08LogArgument = N3.frac (213327250743380233794023591596649) (170543047946233714585129506250000) := rfl
  have hInt10 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213327250743380233794023591596649 : Int) * 1 * (170543047946233714585129506250000 : Int) = (213327250743380233794023591596649 : Int) * 170543047946233714585129506250000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P08LogArgument / pow2z q11EdgeS004G036082P08LogK) = N3.frac (213327250743380233794023591596649) (170543047946233714585129506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (170543047946233714585129506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1375346550555 : Int)-1) * 170543047946233714585129506250000 < (213327250743380233794023591596649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14933504814297892674692854422623 rfl
  have hInt18 : (213327250743380233794023591596649 : Int) * 1099511627776 ≤ (1375346550555 : Int) * 170543047946233714585129506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155609543131935821910436651827376 rfl
  have hBridge19 : (rup (q11EdgeS004G036082P08LogArgument / pow2z q11EdgeS004G036082P08LogK)) = N3.frac (1375346550555) 1099511627776 := root129_rup_cert (1375346550555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P08LogUp = N3.frac (1375346550555) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1375346550555 : Int) * 1099511627776 = (1375346550555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082P08LogArgument / pow2z q11EdgeS004G036082P08LogK)) = q11EdgeS004G036082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P08LogY_exact : logCoordinate q11EdgeS004G036082P08LogDown = q11EdgeS004G036082P08LogY := by
  have hBridge1 : q11EdgeS004G036082P08LogDown = N3.frac (687673275277) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((687673275277 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (137917461389 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082P08LogDown - (1 : Rat)) = N3.frac (137917461389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((687673275277 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1237429089165 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082P08LogDown + (1 : Rat)) = N3.frac (1237429089165) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137917461389 : Int) * 549755813888 * (1237429089165 : Int) = (137917461389 : Int) * 549755813888 * (1237429089165 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082P08LogDown - (1 : Rat)) / (q11EdgeS004G036082P08LogDown + (1 : Rat))) = N3.frac (137917461389) (1237429089165) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082P08LogDown = ((q11EdgeS004G036082P08LogDown - (1 : Rat)) / (q11EdgeS004G036082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082P08LogDown = N3.frac (137917461389) (1237429089165) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt23 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137917461389 : Int) * 1237429089165 = (137917461389 : Int) * 1237429089165 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082P08LogDown = q11EdgeS004G036082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082P08LogH0 : Rat := ((24106725425150830398578819596376686230945744354530438046987132602878474880683422896319298578528042653274573446110433784116 : Rat) / 24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375)
def q11EdgeS004G036082P08LogH1 : Rat := ((5265286272036127851607090454168901476245444456683634508028423580122280611878202126871593035249021 : Rat) / 15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375)
def q11EdgeS004G036082P08LogH2 : Rat := ((2066106262693365303635810586713199811070849789512143549766697087200412576 : Rat) / 10238795939388130548840434148569105178569421209549436938631561642308109375)
def q11EdgeS004G036082P08LogH3 : Rat := ((964557945175635012209353627821977027053033591781 : Rat) / 6686644671045890135897317110330403416762135294375)
def q11EdgeS004G036082P08LogH4 : Rat := ((210058386336207573785844 : Rat) / 1871504250869881858263275)
def q11EdgeS004G036082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P08LogP1 : Rat := ((19021226155986305809321 : Rat) / 1531230750711721520397225)
def q11EdgeS004G036082P08LogP2 : Rat := ((361807044477177575740142895131010352810481041 : Rat) / 2344667611925182255444513791934037561721787700625)
def q11EdgeS004G036082P08LogP3 : Rat := ((6882013617829390794069001192457610688224878931553998605074831583161 : Rat) / 3590227147577656166476515870277478439238628216335516848611067069380765625)
def q11EdgeS004G036082P08LogP4 : Rat := ((130904337433310352510952864839145506219515635445418952081116510600234107598352381820443681 : Rat) / 5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625)
def q11EdgeS004G036082P08LogP5 : Rat := ((2489961007118540153889396999748017540625422909359767654160632586885785093801723936976431000299237267092005350601 : Rat) / 8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625)
def q11EdgeS004G036082P08LogP6 : Rat := ((47362111435989180166882507177451437246900206974922068547167199195110625780476189852038248189809221906813425772149870746648381658751921 : Rat) / 12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625)
theorem q11EdgeS004G036082P08LogH6_exact : hsum (q11EdgeS004G036082P08LogY ^ 2) 6 0 = q11EdgeS004G036082P08LogH6 := by
  have hBridge1 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt2 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge6 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge8 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082P08LogH5_exact : hsum (q11EdgeS004G036082P08LogY ^ 2) 5 1 = q11EdgeS004G036082P08LogH5 := by
  have hBridge1 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt2 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge6 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge8 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19021226155986305809321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1531230750711721520397225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH6)) = q11EdgeS004G036082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 5 0 q11EdgeS004G036082P08LogH6 q11EdgeS004G036082P08LogH5 q11EdgeS004G036082P08LogH6_exact hBridge32
theorem q11EdgeS004G036082P08LogH4_exact : hsum (q11EdgeS004G036082P08LogY ^ 2) 4 2 = q11EdgeS004G036082P08LogH4 := by
  have hBridge1 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt2 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge6 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge8 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P08LogH4 = N3.frac (210058386336207573785844) (1871504250869881858263275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16843538257828936724369475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19021226155986305809321 : Int) * (1 : Int) * (16843538257828936724369475 : Int) = (19021226155986305809321 : Int) * 1531230750711721520397225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH5) = N3.frac (19021226155986305809321) (16843538257828936724369475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16843538257828936724369475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1871504250869881858263275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16843538257828936724369475 + (19021226155986305809321 : Int) * 9) * (1871504250869881858263275 : Int) = (210058386336207573785844 : Int) * 9 * 16843538257828936724369475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH5)) = N3.frac (210058386336207573785844) (1871504250869881858263275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1871504250869881858263275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1871504250869881858263275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210058386336207573785844 : Int) * 1871504250869881858263275 = (210058386336207573785844 : Int) * 1871504250869881858263275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH5)) = q11EdgeS004G036082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 4 1 q11EdgeS004G036082P08LogH5 q11EdgeS004G036082P08LogH4 q11EdgeS004G036082P08LogH5_exact hBridge32
theorem q11EdgeS004G036082P08LogH3_exact : hsum (q11EdgeS004G036082P08LogY ^ 2) 3 3 = q11EdgeS004G036082P08LogH3 := by
  have hBridge1 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt2 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge6 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge8 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P08LogH3 = N3.frac (964557945175635012209353627821977027053033591781) (6686644671045890135897317110330403416762135294375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P08LogH4 = N3.frac (210058386336207573785844) (1871504250869881858263275) := rfl
  have hInt19 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1871504250869881858263275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (955234953006555733699616730047200488108876470625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19021226155986305809321 : Int) * (210058386336207573785844 : Int) * (955234953006555733699616730047200488108876470625 : Int) = (1331856024154182644248128253539505563451017308 : Int) * 1531230750711721520397225 * 1871504250869881858263275 := rfl
  have hBridge23 : ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH4) = N3.frac (1331856024154182644248128253539505563451017308) (955234953006555733699616730047200488108876470625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (955234953006555733699616730047200488108876470625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6686644671045890135897317110330403416762135294375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 955234953006555733699616730047200488108876470625 + (1331856024154182644248128253539505563451017308 : Int) * 7) * (6686644671045890135897317110330403416762135294375 : Int) = (964557945175635012209353627821977027053033591781 : Int) * 7 * 955234953006555733699616730047200488108876470625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH4)) = N3.frac (964557945175635012209353627821977027053033591781) (6686644671045890135897317110330403416762135294375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6686644671045890135897317110330403416762135294375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6686644671045890135897317110330403416762135294375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (964557945175635012209353627821977027053033591781 : Int) * 6686644671045890135897317110330403416762135294375 = (964557945175635012209353627821977027053033591781 : Int) * 6686644671045890135897317110330403416762135294375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH4)) = q11EdgeS004G036082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 3 2 q11EdgeS004G036082P08LogH4 q11EdgeS004G036082P08LogH3 q11EdgeS004G036082P08LogH4_exact hBridge32
theorem q11EdgeS004G036082P08LogH2_exact : hsum (q11EdgeS004G036082P08LogY ^ 2) 2 4 = q11EdgeS004G036082P08LogH2 := by
  have hBridge1 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt2 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge6 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge8 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P08LogH2 = N3.frac (2066106262693365303635810586713199811070849789512143549766697087200412576) (10238795939388130548840434148569105178569421209549436938631561642308109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P08LogH3 = N3.frac (964557945175635012209353627821977027053033591781) (6686644671045890135897317110330403416762135294375) := rfl
  have hInt19 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6686644671045890135897317110330403416762135294375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10238795939388130548840434148569105178569421209549436938631561642308109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19021226155986305809321 : Int) * (964557945175635012209353627821977027053033591781 : Int) * (10238795939388130548840434148569105178569421209549436938631561642308109375 : Int) = (18347074815739193867723756999378775356965547602256162040384758738790701 : Int) * 1531230750711721520397225 * 6686644671045890135897317110330403416762135294375 := rfl
  have hBridge23 : ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH3) = N3.frac (18347074815739193867723756999378775356965547602256162040384758738790701) (10238795939388130548840434148569105178569421209549436938631561642308109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10238795939388130548840434148569105178569421209549436938631561642308109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10238795939388130548840434148569105178569421209549436938631561642308109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10238795939388130548840434148569105178569421209549436938631561642308109375 + (18347074815739193867723756999378775356965547602256162040384758738790701 : Int) * 5) * (10238795939388130548840434148569105178569421209549436938631561642308109375 : Int) = (2066106262693365303635810586713199811070849789512143549766697087200412576 : Int) * 5 * 10238795939388130548840434148569105178569421209549436938631561642308109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH3)) = N3.frac (2066106262693365303635810586713199811070849789512143549766697087200412576) (10238795939388130548840434148569105178569421209549436938631561642308109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10238795939388130548840434148569105178569421209549436938631561642308109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10238795939388130548840434148569105178569421209549436938631561642308109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2066106262693365303635810586713199811070849789512143549766697087200412576 : Int) * 10238795939388130548840434148569105178569421209549436938631561642308109375 = (2066106262693365303635810586713199811070849789512143549766697087200412576 : Int) * 10238795939388130548840434148569105178569421209549436938631561642308109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH3)) = q11EdgeS004G036082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 2 3 q11EdgeS004G036082P08LogH3 q11EdgeS004G036082P08LogH2 q11EdgeS004G036082P08LogH3_exact hBridge32
theorem q11EdgeS004G036082P08LogH1_exact : hsum (q11EdgeS004G036082P08LogY ^ 2) 1 5 = q11EdgeS004G036082P08LogH1 := by
  have hBridge1 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt2 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge6 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge8 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P08LogH1 = N3.frac (5265286272036127851607090454168901476245444456683634508028423580122280611878202126871593035249021) (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P08LogH2 = N3.frac (2066106262693365303635810586713199811070849789512143549766697087200412576) (10238795939388130548840434148569105178569421209549436938631561642308109375) := rfl
  have hInt19 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10238795939388130548840434148569105178569421209549436938631561642308109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19021226155986305809321 : Int) * (2066106262693365303635810586713199811070849789512143549766697087200412576 : Int) * (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 : Int) = (39299874484990153468055963221674630794647928963316448376252840024628975428726381515896786420896 : Int) * 1531230750711721520397225 * 10238795939388130548840434148569105178569421209549436938631561642308109375 := rfl
  have hBridge23 : ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH2) = N3.frac (39299874484990153468055963221674630794647928963316448376252840024628975428726381515896786420896) (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 + (39299874484990153468055963221674630794647928963316448376252840024628975428726381515896786420896 : Int) * 3) * (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 : Int) = (5265286272036127851607090454168901476245444456683634508028423580122280611878202126871593035249021 : Int) * 3 * 15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH2)) = N3.frac (5265286272036127851607090454168901476245444456683634508028423580122280611878202126871593035249021) (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5265286272036127851607090454168901476245444456683634508028423580122280611878202126871593035249021 : Int) * 15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 = (5265286272036127851607090454168901476245444456683634508028423580122280611878202126871593035249021 : Int) * 15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH2)) = q11EdgeS004G036082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 1 4 q11EdgeS004G036082P08LogH2 q11EdgeS004G036082P08LogH1 q11EdgeS004G036082P08LogH2_exact hBridge32
theorem q11EdgeS004G036082P08LogH0_exact : hsum (q11EdgeS004G036082P08LogY ^ 2) 0 6 = q11EdgeS004G036082P08LogH0 := by
  have hBridge1 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt2 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge6 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge8 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P08LogH0 = N3.frac (24106725425150830398578819596376686230945744354530438046987132602878474880683422896319298578528042653274573446110433784116) (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P08LogH1 = N3.frac (5265286272036127851607090454168901476245444456683634508028423580122280611878202126871593035249021) (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375) := rfl
  have hInt19 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19021226155986305809321 : Int) * (5265286272036127851607090454168901476245444456683634508028423580122280611878202126871593035249021 : Int) * (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 : Int) = (100152200956409222633760091781518697888479071128028288015859513346737400064171368237069371003217025273820087538177924741 : Int) * 1531230750711721520397225 * 15677959192653413094417103472841680536352389583160954178956512220292954909348427236067088746484375 := rfl
  have hBridge23 : ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH1) = N3.frac (100152200956409222633760091781518697888479071128028288015859513346737400064171368237069371003217025273820087538177924741) (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 + (100152200956409222633760091781518697888479071128028288015859513346737400064171368237069371003217025273820087538177924741 : Int) * 1) * (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 : Int) = (24106725425150830398578819596376686230945744354530438046987132602878474880683422896319298578528042653274573446110433784116 : Int) * 1 * 24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH1)) = N3.frac (24106725425150830398578819596376686230945744354530438046987132602878474880683422896319298578528042653274573446110433784116) (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24106725425150830398578819596376686230945744354530438046987132602878474880683422896319298578528042653274573446110433784116 : Int) * 24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 = (24106725425150830398578819596376686230945744354530438046987132602878474880683422896319298578528042653274573446110433784116 : Int) * 24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P08LogY ^ 2) * q11EdgeS004G036082P08LogH1)) = q11EdgeS004G036082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 0 5 q11EdgeS004G036082P08LogH1 q11EdgeS004G036082P08LogH0 q11EdgeS004G036082P08LogH1_exact hBridge32
theorem q11EdgeS004G036082P08LogP0_exact : (q11EdgeS004G036082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P08LogP0 := by
  have hBridge1 : q11EdgeS004G036082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082P08LogP1_exact : (q11EdgeS004G036082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P08LogP1 := by
  have hBridge1 : q11EdgeS004G036082P08LogP1 = N3.frac (19021226155986305809321) (1531230750711721520397225) := rfl
  have hBridge2 : q11EdgeS004G036082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt4 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge8 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge10 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19021226155986305809321 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1 * 1531230750711721520397225 := rfl
  have hBridge15 : (q11EdgeS004G036082P08LogP0 * (q11EdgeS004G036082P08LogY ^ 2)) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19021226155986305809321 : Int) * 1531230750711721520397225 = (19021226155986305809321 : Int) * 1531230750711721520397225 := rfl
  have hBridge19 : (q11EdgeS004G036082P08LogP0 * (q11EdgeS004G036082P08LogY ^ 2)) = q11EdgeS004G036082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 0 q11EdgeS004G036082P08LogP0 q11EdgeS004G036082P08LogP1 q11EdgeS004G036082P08LogP0_exact hBridge19
theorem q11EdgeS004G036082P08LogP2_exact : (q11EdgeS004G036082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P08LogP2 := by
  have hBridge1 : q11EdgeS004G036082P08LogP2 = N3.frac (361807044477177575740142895131010352810481041) (2344667611925182255444513791934037561721787700625) := rfl
  have hBridge2 : q11EdgeS004G036082P08LogP1 = N3.frac (19021226155986305809321) (1531230750711721520397225) := rfl
  have hBridge3 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt4 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge8 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge10 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge9.trans hBridge8
  have hInt11 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2344667611925182255444513791934037561721787700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19021226155986305809321 : Int) * (19021226155986305809321 : Int) * (2344667611925182255444513791934037561721787700625 : Int) = (361807044477177575740142895131010352810481041 : Int) * 1531230750711721520397225 * 1531230750711721520397225 := rfl
  have hBridge15 : (q11EdgeS004G036082P08LogP1 * (q11EdgeS004G036082P08LogY ^ 2)) = N3.frac (361807044477177575740142895131010352810481041) (2344667611925182255444513791934037561721787700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2344667611925182255444513791934037561721787700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2344667611925182255444513791934037561721787700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361807044477177575740142895131010352810481041 : Int) * 2344667611925182255444513791934037561721787700625 = (361807044477177575740142895131010352810481041 : Int) * 2344667611925182255444513791934037561721787700625 := rfl
  have hBridge19 : (q11EdgeS004G036082P08LogP1 * (q11EdgeS004G036082P08LogY ^ 2)) = q11EdgeS004G036082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 1 q11EdgeS004G036082P08LogP1 q11EdgeS004G036082P08LogP2 q11EdgeS004G036082P08LogP1_exact hBridge19
theorem q11EdgeS004G036082P08LogP3_exact : (q11EdgeS004G036082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P08LogP3 := by
  have hBridge1 : q11EdgeS004G036082P08LogP3 = N3.frac (6882013617829390794069001192457610688224878931553998605074831583161) (3590227147577656166476515870277478439238628216335516848611067069380765625) := rfl
  have hBridge2 : q11EdgeS004G036082P08LogP2 = N3.frac (361807044477177575740142895131010352810481041) (2344667611925182255444513791934037561721787700625) := rfl
  have hBridge3 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt4 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge8 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge10 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge9.trans hBridge8
  have hInt11 : (2344667611925182255444513791934037561721787700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3590227147577656166476515870277478439238628216335516848611067069380765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (361807044477177575740142895131010352810481041 : Int) * (19021226155986305809321 : Int) * (3590227147577656166476515870277478439238628216335516848611067069380765625 : Int) = (6882013617829390794069001192457610688224878931553998605074831583161 : Int) * 2344667611925182255444513791934037561721787700625 * 1531230750711721520397225 := rfl
  have hBridge15 : (q11EdgeS004G036082P08LogP2 * (q11EdgeS004G036082P08LogY ^ 2)) = N3.frac (6882013617829390794069001192457610688224878931553998605074831583161) (3590227147577656166476515870277478439238628216335516848611067069380765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3590227147577656166476515870277478439238628216335516848611067069380765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3590227147577656166476515870277478439238628216335516848611067069380765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6882013617829390794069001192457610688224878931553998605074831583161 : Int) * 3590227147577656166476515870277478439238628216335516848611067069380765625 = (6882013617829390794069001192457610688224878931553998605074831583161 : Int) * 3590227147577656166476515870277478439238628216335516848611067069380765625 := rfl
  have hBridge19 : (q11EdgeS004G036082P08LogP2 * (q11EdgeS004G036082P08LogY ^ 2)) = q11EdgeS004G036082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 2 q11EdgeS004G036082P08LogP2 q11EdgeS004G036082P08LogP3 q11EdgeS004G036082P08LogP2_exact hBridge19
theorem q11EdgeS004G036082P08LogP4_exact : (q11EdgeS004G036082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P08LogP4 := by
  have hBridge1 : q11EdgeS004G036082P08LogP4 = N3.frac (130904337433310352510952864839145506219515635445418952081116510600234107598352381820443681) (5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625) := rfl
  have hBridge2 : q11EdgeS004G036082P08LogP3 = N3.frac (6882013617829390794069001192457610688224878931553998605074831583161) (3590227147577656166476515870277478439238628216335516848611067069380765625) := rfl
  have hBridge3 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt4 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge8 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge10 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge9.trans hBridge8
  have hInt11 : (3590227147577656166476515870277478439238628216335516848611067069380765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6882013617829390794069001192457610688224878931553998605074831583161 : Int) * (19021226155986305809321 : Int) * (5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625 : Int) = (130904337433310352510952864839145506219515635445418952081116510600234107598352381820443681 : Int) * 3590227147577656166476515870277478439238628216335516848611067069380765625 * 1531230750711721520397225 := rfl
  have hBridge15 : (q11EdgeS004G036082P08LogP3 * (q11EdgeS004G036082P08LogY ^ 2)) = N3.frac (130904337433310352510952864839145506219515635445418952081116510600234107598352381820443681) (5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130904337433310352510952864839145506219515635445418952081116510600234107598352381820443681 : Int) * 5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625 = (130904337433310352510952864839145506219515635445418952081116510600234107598352381820443681 : Int) * 5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625 := rfl
  have hBridge19 : (q11EdgeS004G036082P08LogP3 * (q11EdgeS004G036082P08LogY ^ 2)) = q11EdgeS004G036082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 3 q11EdgeS004G036082P08LogP3 q11EdgeS004G036082P08LogP4 q11EdgeS004G036082P08LogP3_exact hBridge19
theorem q11EdgeS004G036082P08LogP5_exact : (q11EdgeS004G036082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P08LogP5 := by
  have hBridge1 : q11EdgeS004G036082P08LogP5 = N3.frac (2489961007118540153889396999748017540625422909359767654160632586885785093801723936976431000299237267092005350601) (8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625) := rfl
  have hBridge2 : q11EdgeS004G036082P08LogP4 = N3.frac (130904337433310352510952864839145506219515635445418952081116510600234107598352381820443681) (5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625) := rfl
  have hBridge3 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt4 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge8 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge10 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge9.trans hBridge8
  have hInt11 : (5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130904337433310352510952864839145506219515635445418952081116510600234107598352381820443681 : Int) * (19021226155986305809321 : Int) * (8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625 : Int) = (2489961007118540153889396999748017540625422909359767654160632586885785093801723936976431000299237267092005350601 : Int) * 5497466210410937059081321996970459408850837905783711205608127661661166007174123836023524625390625 * 1531230750711721520397225 := rfl
  have hBridge15 : (q11EdgeS004G036082P08LogP4 * (q11EdgeS004G036082P08LogY ^ 2)) = N3.frac (2489961007118540153889396999748017540625422909359767654160632586885785093801723936976431000299237267092005350601) (8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2489961007118540153889396999748017540625422909359767654160632586885785093801723936976431000299237267092005350601 : Int) * 8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625 = (2489961007118540153889396999748017540625422909359767654160632586885785093801723936976431000299237267092005350601 : Int) * 8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625 := rfl
  have hBridge19 : (q11EdgeS004G036082P08LogP4 * (q11EdgeS004G036082P08LogY ^ 2)) = q11EdgeS004G036082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 4 q11EdgeS004G036082P08LogP4 q11EdgeS004G036082P08LogP5 q11EdgeS004G036082P08LogP4_exact hBridge19
theorem q11EdgeS004G036082P08LogP6_exact : (q11EdgeS004G036082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P08LogP6 := by
  have hBridge1 : q11EdgeS004G036082P08LogP6 = N3.frac (47362111435989180166882507177451437246900206974922068547167199195110625780476189852038248189809221906813425772149870746648381658751921) (12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625) := rfl
  have hBridge2 : q11EdgeS004G036082P08LogP5 = N3.frac (2489961007118540153889396999748017540625422909359767654160632586885785093801723936976431000299237267092005350601) (8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625) := rfl
  have hBridge3 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hInt4 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge8 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge10 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge9.trans hBridge8
  have hInt11 : (8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2489961007118540153889396999748017540625422909359767654160632586885785093801723936976431000299237267092005350601 : Int) * (19021226155986305809321 : Int) * (12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625 : Int) = (47362111435989180166882507177451437246900206974922068547167199195110625780476189852038248189809221906813425772149870746648381658751921 : Int) * 8417889312379861970785929956156747057046054060413831993405511343082557298398958328028833618222990804623640788070791015625 * 1531230750711721520397225 := rfl
  have hBridge15 : (q11EdgeS004G036082P08LogP5 * (q11EdgeS004G036082P08LogY ^ 2)) = N3.frac (47362111435989180166882507177451437246900206974922068547167199195110625780476189852038248189809221906813425772149870746648381658751921) (12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47362111435989180166882507177451437246900206974922068547167199195110625780476189852038248189809221906813425772149870746648381658751921 : Int) * 12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625 = (47362111435989180166882507177451437246900206974922068547167199195110625780476189852038248189809221906813425772149870746648381658751921 : Int) * 12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625 := rfl
  have hBridge19 : (q11EdgeS004G036082P08LogP5 * (q11EdgeS004G036082P08LogY ^ 2)) = q11EdgeS004G036082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08LogY ^ 2) 5 q11EdgeS004G036082P08LogP5 q11EdgeS004G036082P08LogP6 q11EdgeS004G036082P08LogP5_exact hBridge19
def q11EdgeS004G036082P08LogPositive : QI := ⟨((246114275567 : Rat) / 1099511627776), ((123057137785 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082P08LogPositive_exact : logPos q11EdgeS004G036082P08LogArgument q11EdgeS004G036082P08LogK = q11EdgeS004G036082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082P08LogArgument q11EdgeS004G036082P08LogK q11EdgeS004G036082P08LogDown q11EdgeS004G036082P08LogUp q11EdgeS004G036082P08LogY q11EdgeS004G036082P08LogH0 q11EdgeS004G036082P08LogP6 q11EdgeS004G036082P08LogPositive
    q11EdgeS004G036082P08LogDown_exact q11EdgeS004G036082P08LogUp_exact q11EdgeS004G036082P08LogY_exact q11EdgeS004G036082P08LogH0_exact q11EdgeS004G036082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P08LogDown = N3.frac (687673275277) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G036082P08LogUp = N3.frac (1375346550555) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082P08LogY = N3.frac (137917461389) (1237429089165) := rfl
  have hBridge7 : q11EdgeS004G036082P08LogH0 = N3.frac (24106725425150830398578819596376686230945744354530438046987132602878474880683422896319298578528042653274573446110433784116) (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375) := rfl
  have hBridge8 : q11EdgeS004G036082P08LogP6 = N3.frac (47362111435989180166882507177451437246900206974922068547167199195110625780476189852038248189809221906813425772149870746648381658751921) (12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (687673275277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687673275276 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1237429089165 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1237429089164 rfl
  have hInt15 : (0 : Int) * 1237429089165 ≤ (137917461389 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137917461389 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G036082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137917461389 : Int) * (24106725425150830398578819596376686230945744354530438046987132602878474880683422896319298578528042653274573446110433784116 : Int) * (29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875 : Int) = (3324738373038464260997281832156478187556227633969816416570604428537315129615862359235475411919703907086741097669380423650859591497124 : Int) * 1237429089165 * 24006573224194421175945059504595167533057265283402409758971273089531737480619251528082229207524825628000753358572255859375 := rfl
  have hBridge21 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0) = N3.frac (3324738373038464260997281832156478187556227633969816416570604428537315129615862359235475411919703907086741097669380423650859591497124) (29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3324738373038464260997281832156478187556227633969816416570604428537315129615862359235475411919703907086741097669380423650859591497124 : Int) * (29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875 : Int) = (6649476746076928521994563664312956375112455267939632833141208857074630259231724718470950823839407814173482195338760847301719182994248 : Int) * 1 * 29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0)) = N3.frac (6649476746076928521994563664312956375112455267939632833141208857074630259231724718470950823839407814173482195338760847301719182994248) (29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15950128055278353313820746862192442702058394027740414354839408496659108291217813848000919452616738695728057677745741037060205531042985937505055809464111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137917461389 : Int) * (47362111435989180166882507177451437246900206974922068547167199195110625780476189852038248189809221906813425772149870746648381658751921 : Int) * (15950128055278353313820746862192442702058394027740414354839408496659108291217813848000919452616738695728057677745741037060205531042985937505055809464111328125 : Int) = (6532062175274553100687782760145673967921915755399922880137943520318941608662452903952318717669212505609073604957297310222218778580253838447078269 : Int) * 1237429089165 * 12889730971203593310365563877561411248075776543998725429251339347520896447001874169005905933354670165446981100059616551935097430034388711181640625 := rfl
  have hBridge31 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) = N3.frac (6532062175274553100687782760145673967921915755399922880137943520318941608662452903952318717669212505609073604957297310222218778580253838447078269) (15950128055278353313820746862192442702058394027740414354839408496659108291217813848000919452616738695728057677745741037060205531042985937505055809464111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1237429089165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (137917461389 : Int) * (137917461389 : Int) * (1531230750711721520397225 : Int) = (19021226155986305809321 : Int) * 1237429089165 * 1237429089165 := rfl
  have hBridge36 : (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) = N3.frac (19021226155986305809321) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G036082P08LogY ^ 2) = (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogY) := pow_two q11EdgeS004G036082P08LogY
  have hBridge38 : (q11EdgeS004G036082P08LogY ^ 2) = N3.frac (19021226155986305809321) (1531230750711721520397225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1531230750711721520397225 - (19021226155986305809321 : Int) * 1) * (1531230750711721520397225 : Int) = (1512209524555735214587904 : Int) * 1 * 1531230750711721520397225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2)) = N3.frac (1512209524555735214587904) (1531230750711721520397225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (15950128055278353313820746862192442702058394027740414354839408496659108291217813848000919452616738695728057677745741037060205531042985937505055809464111328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1531230750711721520397225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15751992671166341203958256456847424289138808260057022919516568916566073332207174603293558148781617604360833896620680606066155809807419875264141721600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1512209524555735214587904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (6532062175274553100687782760145673967921915755399922880137943520318941608662452903952318717669212505609073604957297310222218778580253838447078269 : Int) * 1531230750711721520397225 * (15751992671166341203958256456847424289138808260057022919516568916566073332207174603293558148781617604360833896620680606066155809807419875264141721600000000000 : Int) = (6532062175274553100687782760145673967921915755399922880137943520318941608662452903952318717669212505609073604957297310222218778580253838447078269 : Int) * 15950128055278353313820746862192442702058394027740414354839408496659108291217813848000919452616738695728057677745741037060205531042985937505055809464111328125 * (1512209524555735214587904 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2))) = N3.frac (6532062175274553100687782760145673967921915755399922880137943520318941608662452903952318717669212505609073604957297310222218778580253838447078269) (15751992671166341203958256456847424289138808260057022919516568916566073332207174603293558148781617604360833896620680606066155809807419875264141721600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15751992671166341203958256456847424289138808260057022919516568916566073332207174603293558148781617604360833896620680606066155809807419875264141721600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7875996335583170601979128228423712144569404130028511459758284458283036666103587301646779074390808802180416948310340303033077904903709937632070860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (6532062175274553100687782760145673967921915755399922880137943520318941608662452903952318717669212505609073604957297310222218778580253838447078269 : Int) * (7875996335583170601979128228423712144569404130028511459758284458283036666103587301646779074390808802180416948310340303033077904903709937632070860800000000000 : Int) = (6532062175274553100687782760145673967921915755399922880137943520318941608662452903952318717669212505609073604957297310222218778580253838447078269 : Int) * 1 * 15751992671166341203958256456847424289138808260057022919516568916566073332207174603293558148781617604360833896620680606066155809807419875264141721600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2)))) = N3.frac (6532062175274553100687782760145673967921915755399922880137943520318941608662452903952318717669212505609073604957297310222218778580253838447078269) (7875996335583170601979128228423712144569404130028511459758284458283036666103587301646779074390808802180416948310340303033077904903709937632070860800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G036082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G036082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G036082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G036082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1375346550555 : Int) * 549755813888 - (687673275277 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G036082P08LogUp - q11EdgeS004G036082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1375346550554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (687673275277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1375346550554 : Int) = (1 : Int) * 1099511627776 * (687673275277 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G036082P08LogUp - q11EdgeS004G036082P08LogDown) / q11EdgeS004G036082P08LogDown) = N3.frac (1) (1375346550554) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (7875996335583170601979128228423712144569404130028511459758284458283036666103587301646779074390808802180416948310340303033077904903709937632070860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6649476746076928521994563664312956375112455267939632833141208857074630259231724718470950823839407814173482195338760847301719182994248 : Int) * 7875996335583170601979128228423712144569404130028511459758284458283036666103587301646779074390808802180416948310340303033077904903709937632070860800000000000 - (6532062175274553100687782760145673967921915755399922880137943520318941608662452903952318717669212505609073604957297310222218778580253838447078269 : Int) * 29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875) * (606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000 : Int) = (135747927927344057221581648557171328875876735934801245202411553952112583832375825791503253032942059710497666082699736116896785353697292815758999537149227051879 : Int) * 29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875 * 7875996335583170601979128228423712144569404130028511459758284458283036666103587301646779074390808802180416948310340303033077904903709937632070860800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2))))) = N3.frac (135747927927344057221581648557171328875876735934801245202411553952112583832375825791503253032942059710497666082699736116896785353697292815758999537149227051879) (606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G036082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((135747927927344057221581648557171328875876735934801245202411553952112583832375825791503253032942059710497666082699736116896785353697292815758999537149227051879 : Int) * 1 + (0 : Int) * 606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000) * (606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000 : Int) = (135747927927344057221581648557171328875876735934801245202411553952112583832375825791503253032942059710497666082699736116896785353697292815758999537149227051879 : Int) * 606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2))))) + ((q11EdgeS004G036082P08LogK : Rat) * L2.lo)) = N3.frac (135747927927344057221581648557171328875876735934801245202411553952112583832375825791503253032942059710497666082699736116896785353697292815758999537149227051879) (606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (7875996335583170601979128228423712144569404130028511459758284458283036666103587301646779074390808802180416948310340303033077904903709937632070860800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6649476746076928521994563664312956375112455267939632833141208857074630259231724718470950823839407814173482195338760847301719182994248 : Int) * 7875996335583170601979128228423712144569404130028511459758284458283036666103587301646779074390808802180416948310340303033077904903709937632070860800000000000 + (6532062175274553100687782760145673967921915755399922880137943520318941608662452903952318717669212505609073604957297310222218778580253838447078269 : Int) * 29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875) * (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 : Int) = (27149585585669998959314785946935449484187833945172244045748628415130765426900988559847454156030143358603744961712706690412041827894302901532071725654015421061 : Int) * 29706432038787779936624083190852924292491631807426419500209929646579733407002572258558827307490204740982421348431881212905740576171875 * 7875996335583170601979128228423712144569404130028511459758284458283036666103587301646779074390808802180416948310340303033077904903709937632070860800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2))))) = N3.frac (27149585585669998959314785946935449484187833945172244045748628415130765426900988559847454156030143358603744961712706690412041827894302901532071725654015421061) (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1375346550554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((27149585585669998959314785946935449484187833945172244045748628415130765426900988559847454156030143358603744961712706690412041827894302901532071725654015421061 : Int) * 1375346550554 + (1 : Int) * 121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000) * (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 : Int) = (27149585585758187891420024556712873497721755460101391397251921489699828196823447732134579072290916466397667994300926045708425650453433734439427803734015421061 : Int) * 121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 * 1375346550554 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2))))) + ((q11EdgeS004G036082P08LogUp - q11EdgeS004G036082P08LogDown) / q11EdgeS004G036082P08LogDown)) = N3.frac (27149585585758187891420024556712873497721755460101391397251921489699828196823447732134579072290916466397667994300926045708425650453433734439427803734015421061) (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G036082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((27149585585758187891420024556712873497721755460101391397251921489699828196823447732134579072290916466397667994300926045708425650453433734439427803734015421061 : Int) * 1 + (0 : Int) * 121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000) * (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 : Int) = (27149585585758187891420024556712873497721755460101391397251921489699828196823447732134579072290916466397667994300926045708425650453433734439427803734015421061 : Int) * 121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2))))) + ((q11EdgeS004G036082P08LogUp - q11EdgeS004G036082P08LogDown) / q11EdgeS004G036082P08LogDown)) + ((q11EdgeS004G036082P08LogK : Rat) * L2.hi)) = N3.frac (27149585585758187891420024556712873497721755460101391397251921489699828196823447732134579072290916466397667994300926045708425650453433734439427803734015421061) (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (246114275567 : Int) * 606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000 ≤ (135747927927344057221581648557171328875876735934801245202411553952112583832375825791503253032942059710497666082699736116896785353697292815758999537149227051879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82497613005364412146954625938069149461507508555113653524518670879094039403170305280002337811770950047654085565191833944283333111465956543415666764492889391104 rfl
  have hInt114 : (135747927927344057221581648557171328875876735934801245202411553952112583832375825791503253032942059710497666082699736116896785353697292815758999537149227051879 : Int) * 1099511627776 < ((246114275567 : Int)+1) * 606451717839904136352392873588625835131844118012195382401387903287793823289976222226801988728092277767892105019896203333546998677585665197669456281600000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523954104834539724205438247650556685670336609457081728876869232408699783886805916946799650916321327720238019454704369389263665566119708654253789517107110608895 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2))))) + ((q11EdgeS004G036082P08LogK : Rat) * L2.lo))) = N3.frac (246114275567) 1099511627776 := root129_rdn_cert (246114275567 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((246114275570 : Int)-1) * 121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 < (27149585585758187891420024556712873497721755460101391397251921489699828196823447732134579072290916466397667994300926045708425650453433734439427803734015421061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92091603860130307884696221000129031943254507794040170716570890467832297926801164586582608942163992318983804699177575058687120229367091384799853705386142990335 rfl
  have hInt118 : (27149585585758187891420024556712873497721755460101391397251921489699828196823447732134579072290916466397667994300926045708425650453433734439427803734015421061 : Int) * 1099511627776 ≤ (246114275570 : Int) * 121290343567980827270478574717725167026368823602439076480277580657558764657995244445360397745618455553578421003979240666709399735517133039533891256320000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29198739707850519385782353717596135083114315808398905763706690189726466731194079858777788803454463234594616304801665608022279506150041654734037550933857009664 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2))))) + ((q11EdgeS004G036082P08LogUp - q11EdgeS004G036082P08LogDown) / q11EdgeS004G036082P08LogDown)) + ((q11EdgeS004G036082P08LogK : Rat) * L2.hi))) = N3.frac (246114275570) 1099511627776 := root129_rup_cert (246114275570 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G036082P08LogPositive.lo = N3.frac (246114275567) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G036082P08LogPositive.hi = N3.frac (123057137785) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (246114275567 : Int) * 1099511627776 = (246114275567 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2))))) + ((q11EdgeS004G036082P08LogK : Rat) * L2.lo))) = q11EdgeS004G036082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (246114275570 : Int) * 549755813888 = (123057137785 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G036082P08LogY * q11EdgeS004G036082P08LogP6) / ((1 : Rat) - (q11EdgeS004G036082P08LogY ^ 2))))) + ((q11EdgeS004G036082P08LogUp - q11EdgeS004G036082P08LogDown) / q11EdgeS004G036082P08LogDown)) + ((q11EdgeS004G036082P08LogK : Rat) * L2.hi))) = q11EdgeS004G036082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G036082P08LogValue : QI := ⟨((246114275567 : Rat) / 1099511627776), ((123057137785 : Rat) / 549755813888)⟩
theorem q11EdgeS004G036082P08LogValue_exact : logI q11EdgeS004G036082P08LogArgument = q11EdgeS004G036082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082P08LogArgument q11EdgeS004G036082P08LogK q11EdgeS004G036082P08LogPositive q11EdgeS004G036082P08LogValue q11EdgeS004G036082P08LogK_exact q11EdgeS004G036082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P08LogArgument = N3.frac (213327250743380233794023591596649) (170543047946233714585129506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (170543047946233714585129506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170543047946233714585129506249999 rfl
  have hInt7 : (0 : Int) * 170543047946233714585129506250000 < (213327250743380233794023591596649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213327250743380233794023591596648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P08LogPositive.lo = N3.frac (246114275567) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G036082P08LogPositive.hi = N3.frac (123057137785) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G036082P08LogValue.lo = N3.frac (246114275567) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G036082P08LogValue.hi = N3.frac (123057137785) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (246114275567 : Int) * 1099511627776 = (246114275567 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G036082P08LogPositive.lo = q11EdgeS004G036082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (123057137785 : Int) * 549755813888 = (123057137785 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G036082P08LogPositive.hi = q11EdgeS004G036082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082P08AtanMagnitude : Rat := ((6096127328701843 : Rat) / 13272696875000000)
def q11EdgeS004G036082P08AtanReduced : Rat := ((6096127328701843 : Rat) / 13272696875000000)
def q11EdgeS004G036082P08AtanRatio : Rat := ((-1080442217596314 : Rat) / 32641521078701843)
def q11EdgeS004G036082P08AtanDown : Rat := ((-36394099973 : Rat) / 1099511627776)
def q11EdgeS004G036082P08AtanUp : Rat := ((-9098524993 : Rat) / 274877906944)
def q11EdgeS004G036082P08AtanIndex : Nat := 2
theorem q11EdgeS004G036082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082P08AtanArgument = q11EdgeS004G036082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082P08AtanArgument = N3.frac (6096127328701843) (13272696875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt5 : (0 : Int) * 13272696875000000 ≤ (6096127328701843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6096127328701843 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P08AtanMagnitude = N3.frac (6096127328701843) (13272696875000000) := rfl
  have hInt8 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6096127328701843 : Int) * 13272696875000000 = (6096127328701843 : Int) * 13272696875000000 := rfl
  have hBridge11 : q11EdgeS004G036082P08AtanArgument = q11EdgeS004G036082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082P08AtanMagnitude = q11EdgeS004G036082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G036082P08AtanMagnitude = N3.frac (6096127328701843) (13272696875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (6096127328701843 : Int) * 1 ≤ (1 : Int) * 13272696875000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7176569546298157 rfl
  have hBridge6 : q11EdgeS004G036082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P08AtanReduced = N3.frac (6096127328701843) (13272696875000000) := rfl
  have hInt8 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6096127328701843 : Int) * 13272696875000000 = (6096127328701843 : Int) * 13272696875000000 := rfl
  have hBridge11 : q11EdgeS004G036082P08AtanMagnitude = q11EdgeS004G036082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P08AtanIndex_exact : atIdx q11EdgeS004G036082P08AtanReduced = q11EdgeS004G036082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G036082P08AtanReduced = N3.frac (6096127328701843) (13272696875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt12 : (1 : Int) * 13272696875000000 ≤ (6096127328701843 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35496321754614744 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt24 : (3 : Int) * 13272696875000000 ≤ (6096127328701843 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8950928004614744 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (6096127328701843 : Int) * 8 < (5 : Int) * 13272696875000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17594465745385255 rfl
  have hBridge37 : q11EdgeS004G036082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G036082P08AtanIndex]
theorem q11EdgeS004G036082P08AtanRatio_exact : (q11EdgeS004G036082P08AtanReduced - (q11EdgeS004G036082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082P08AtanReduced * ((q11EdgeS004G036082P08AtanIndex : Rat) / 4)) = q11EdgeS004G036082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G036082P08AtanReduced = N3.frac (6096127328701843) (13272696875000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G036082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G036082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6096127328701843 : Int) * 2 - (1 : Int) * 13272696875000000) * (13272696875000000 : Int) = (-540221108798157 : Int) * 13272696875000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G036082P08AtanReduced - ((q11EdgeS004G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-540221108798157) (13272696875000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6096127328701843 : Int) * (1 : Int) * (26545393750000000 : Int) = (6096127328701843 : Int) * 13272696875000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G036082P08AtanReduced * ((q11EdgeS004G036082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (6096127328701843) (26545393750000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 26545393750000000 + (6096127328701843 : Int) * 1) * (26545393750000000 : Int) = (32641521078701843 : Int) * 1 * 26545393750000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082P08AtanReduced * ((q11EdgeS004G036082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (32641521078701843) (26545393750000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32641521078701843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32641521078701843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-540221108798157 : Int) * 26545393750000000 * (32641521078701843 : Int) = (-1080442217596314 : Int) * 13272696875000000 * (32641521078701843 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P08AtanReduced - ((q11EdgeS004G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P08AtanReduced * ((q11EdgeS004G036082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1080442217596314) (32641521078701843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082P08AtanRatio = N3.frac (-1080442217596314) (32641521078701843) := rfl
  have hInt35 : (32641521078701843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32641521078701843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1080442217596314 : Int) * 32641521078701843 = (-1080442217596314 : Int) * 32641521078701843 := rfl
  have hBridge38 : ((q11EdgeS004G036082P08AtanReduced - ((q11EdgeS004G036082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P08AtanReduced * ((q11EdgeS004G036082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082P08AtanDown_exact : rdn q11EdgeS004G036082P08AtanRatio = q11EdgeS004G036082P08AtanDown := by
  have hBridge1 : q11EdgeS004G036082P08AtanRatio = N3.frac (-1080442217596314) (32641521078701843) := rfl
  have hInt2 : 0 < (32641521078701843 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-36394099973 : Int) * 32641521078701843 ≤ (-1080442217596314 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21827279003732575 rfl
  have hInt4 : (-1080442217596314 : Int) * 1099511627776 < ((-36394099973 : Int)+1) * 32641521078701843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10814242074969267 rfl
  have hBridge5 : (rdn q11EdgeS004G036082P08AtanRatio) = N3.frac (-36394099973) 1099511627776 := root129_rdn_cert (-36394099973 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-36394099973 : Int) * 1099511627776 = (-36394099973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082P08AtanRatio) = q11EdgeS004G036082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082P08AtanUp_exact : rup q11EdgeS004G036082P08AtanRatio = q11EdgeS004G036082P08AtanUp := by
  have hBridge1 : q11EdgeS004G036082P08AtanRatio = N3.frac (-1080442217596314) (32641521078701843) := rfl
  have hInt2 : 0 < (32641521078701843 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-36394099972 : Int)-1) * 32641521078701843 < (-1080442217596314 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21827279003732574 rfl
  have hInt4 : (-1080442217596314 : Int) * 1099511627776 ≤ (-36394099972 : Int) * 32641521078701843 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10814242074969268 rfl
  have hBridge5 : (rup q11EdgeS004G036082P08AtanRatio) = N3.frac (-36394099972) 1099511627776 := root129_rup_cert (-36394099972 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P08AtanUp = N3.frac (-9098524993) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-36394099972 : Int) * 274877906944 = (-9098524993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082P08AtanRatio) = q11EdgeS004G036082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082P08AtanH0 : Rat := ((116158834689542941449774906957258462342189957830848179345622092569305080857260820902175781890093508149117840208462206355089 : Rat) / (45 * 2 ^ 400))
def q11EdgeS004G036082P08AtanH1 : Rat := ((32018759822195959157619230006390259069262163662105048565662719921599610721764181153102241756989639 : Rat) / (45 * 2 ^ 320))
def q11EdgeS004G036082P08AtanH2 : Rat := ((15889189726925810670376775547431105525758750368820882297142738354680910369 : Rat) / (45 * 2 ^ 240))
def q11EdgeS004G036082P08AtanH3 : Rat := ((13142315969846118173588695294759161841252380968909 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G036082P08AtanH4 : Rat := ((1207842112831392586760125 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G036082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P08AtanP1 : Rat := ((1324530512844718600729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G036082P08AtanP2 : Rat := ((1754381079456693266152561400913559719331441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G036082P08AtanP3 : Rat := ((2323731270897844944228094925801222966807607993823824812895220489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G036082P08AtanP4 : Rat := ((3077852971955632291298098437646059257184034165273424153916826766739741254760011136481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G036082P08AtanP5 : Rat := ((4076710175405034935796759256017512777967188683444615595509717737752226685963087497765272126184687365094649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G036082P08AtanP6 : Rat := ((5399727019348513645834585927101214112243415213006823904116930749768698364454563800386586921971607147169382200899365859925399121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G036082P08AtanH6_exact : hsum (-q11EdgeS004G036082P08AtanDown ^ 2) 6 0 = q11EdgeS004G036082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge8 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (-1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082P08AtanH5_exact : hsum (-q11EdgeS004G036082P08AtanDown ^ 2) 5 1 = q11EdgeS004G036082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge8 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (-1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1324530512844718600729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH6)) = q11EdgeS004G036082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P08AtanDown ^ 2) 5 0 q11EdgeS004G036082P08AtanH6 q11EdgeS004G036082P08AtanH5 q11EdgeS004G036082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_37ef78a84ee5a9a7 : q11EdgeS004G036082P08AtanH4 = N3.frac (1207842112831392586760125) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanH4_exact : hsum (-q11EdgeS004G036082P08AtanDown ^ 2) 4 2 = q11EdgeS004G036082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge8 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (-1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P08AtanH4 = N3.frac (1207842112831392586760125) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_37ef78a84ee5a9a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1324530512844718600729 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-120411864804065327339 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH5) = N3.frac (-120411864804065327339) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-120411864804065327339 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207842112831392586760125 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH5)) = N3.frac (1207842112831392586760125) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207842112831392586760125 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207842112831392586760125 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH5)) = q11EdgeS004G036082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P08AtanDown ^ 2) 4 1 q11EdgeS004G036082P08AtanH5 q11EdgeS004G036082P08AtanH4 q11EdgeS004G036082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d75d8d72927788c : q11EdgeS004G036082P08AtanH3 = N3.frac (13142315969846118173588695294759161841252380968909) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanH3_exact : hsum (-q11EdgeS004G036082P08AtanDown ^ 2) 3 3 = q11EdgeS004G036082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge8 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (-1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P08AtanH3 = N3.frac (13142315969846118173588695294759161841252380968909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d75d8d72927788c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P08AtanH4 = N3.frac (1207842112831392586760125) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_37ef78a84ee5a9a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1324530512844718600729 : Int) * (1207842112831392586760125 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1599823733144012892066885669626476521573131125 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH4) = N3.frac (-1599823733144012892066885669626476521573131125) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1599823733144012892066885669626476521573131125 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13142315969846118173588695294759161841252380968909 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH4)) = N3.frac (13142315969846118173588695294759161841252380968909) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13142315969846118173588695294759161841252380968909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13142315969846118173588695294759161841252380968909 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH4)) = q11EdgeS004G036082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P08AtanDown ^ 2) 3 2 q11EdgeS004G036082P08AtanH4 q11EdgeS004G036082P08AtanH3 q11EdgeS004G036082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0eba7f2ec399aa4d : q11EdgeS004G036082P08AtanH2 = N3.frac (15889189726925810670376775547431105525758750368820882297142738354680910369) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanH2_exact : hsum (-q11EdgeS004G036082P08AtanDown ^ 2) 2 4 = q11EdgeS004G036082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge8 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (-1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P08AtanH2 = N3.frac (15889189726925810670376775547431105525758750368820882297142738354680910369) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0eba7f2ec399aa4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P08AtanH3 = N3.frac (13142315969846118173588695294759161841252380968909) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d75d8d72927788c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1324530512844718600729 : Int) * (13142315969846118173588695294759161841252380968909 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-2486771215929659174580391851032223337720940611937665190343491390533523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH3) = N3.frac (-2486771215929659174580391851032223337720940611937665190343491390533523) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-2486771215929659174580391851032223337720940611937665190343491390533523 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15889189726925810670376775547431105525758750368820882297142738354680910369 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH3)) = N3.frac (15889189726925810670376775547431105525758750368820882297142738354680910369) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15889189726925810670376775547431105525758750368820882297142738354680910369 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15889189726925810670376775547431105525758750368820882297142738354680910369 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH3)) = q11EdgeS004G036082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P08AtanDown ^ 2) 2 3 q11EdgeS004G036082P08AtanH3 q11EdgeS004G036082P08AtanH2 q11EdgeS004G036082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_22c28d8ab5344695 : q11EdgeS004G036082P08AtanH1 = N3.frac (32018759822195959157619230006390259069262163662105048565662719921599610721764181153102241756989639) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanH1_exact : hsum (-q11EdgeS004G036082P08AtanDown ^ 2) 1 5 = q11EdgeS004G036082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge8 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (-1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P08AtanH1 = N3.frac (32018759822195959157619230006390259069262163662105048565662719921599610721764181153102241756989639) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22c28d8ab5344695
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P08AtanH2 = N3.frac (15889189726925810670376775547431105525758750368820882297142738354680910369) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0eba7f2ec399aa4d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1324530512844718600729 : Int) * (15889189726925810670376775547431105525758750368820882297142738354680910369 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-21045716617692078306095586153022649778404173244742983542904195733685164945427097242189547059001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH2) = N3.frac (-21045716617692078306095586153022649778404173244742983542904195733685164945427097242189547059001) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-21045716617692078306095586153022649778404173244742983542904195733685164945427097242189547059001 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32018759822195959157619230006390259069262163662105048565662719921599610721764181153102241756989639 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH2)) = N3.frac (32018759822195959157619230006390259069262163662105048565662719921599610721764181153102241756989639) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32018759822195959157619230006390259069262163662105048565662719921599610721764181153102241756989639 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32018759822195959157619230006390259069262163662105048565662719921599610721764181153102241756989639 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH2)) = q11EdgeS004G036082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P08AtanDown ^ 2) 1 4 q11EdgeS004G036082P08AtanH2 q11EdgeS004G036082P08AtanH1 q11EdgeS004G036082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a8a714d9010418b : q11EdgeS004G036082P08AtanH0 = N3.frac (116158834689542941449774906957258462342189957830848179345622092569305080857260820902175781890093508149117840208462206355089) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanH0_exact : hsum (-q11EdgeS004G036082P08AtanDown ^ 2) 0 6 = q11EdgeS004G036082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge8 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (-1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P08AtanH0 = N3.frac (116158834689542941449774906957258462342189957830848179345622092569305080857260820902175781890093508149117840208462206355089) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a8a714d9010418b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P08AtanH1 = N3.frac (32018759822195959157619230006390259069262163662105048565662719921599610721764181153102241756989639) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_22c28d8ab5344695
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1324530512844718600729 : Int) * (32018759822195959157619230006390259069262163662105048565662719921599610721764181153102241756989639 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-42409824367945084741455782877072002646802846466878731757578475024062133497032856158259007512694265497802530311430846831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH1) = N3.frac (-42409824367945084741455782877072002646802846466878731757578475024062133497032856158259007512694265497802530311430846831) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-42409824367945084741455782877072002646802846466878731757578475024062133497032856158259007512694265497802530311430846831 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116158834689542941449774906957258462342189957830848179345622092569305080857260820902175781890093508149117840208462206355089 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH1)) = N3.frac (116158834689542941449774906957258462342189957830848179345622092569305080857260820902175781890093508149117840208462206355089) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116158834689542941449774906957258462342189957830848179345622092569305080857260820902175781890093508149117840208462206355089 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116158834689542941449774906957258462342189957830848179345622092569305080857260820902175781890093508149117840208462206355089 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P08AtanDown ^ 2)) * q11EdgeS004G036082P08AtanH1)) = q11EdgeS004G036082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P08AtanDown ^ 2) 0 5 q11EdgeS004G036082P08AtanH1 q11EdgeS004G036082P08AtanH0 q11EdgeS004G036082P08AtanH1_exact hBridge33
theorem q11EdgeS004G036082P08AtanP0_exact : (q11EdgeS004G036082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G036082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e030884dccdb833a : q11EdgeS004G036082P08AtanP1 = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanP1_exact : (q11EdgeS004G036082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G036082P08AtanP1 = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e030884dccdb833a
  have hBridge2 : q11EdgeS004G036082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge10 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1324530512844718600729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P08AtanP0 * (q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1324530512844718600729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1324530512844718600729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P08AtanP0 * (q11EdgeS004G036082P08AtanDown ^ 2)) = q11EdgeS004G036082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08AtanDown ^ 2) 0 q11EdgeS004G036082P08AtanP0 q11EdgeS004G036082P08AtanP1 q11EdgeS004G036082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f963ae1f8f22c7d8 : q11EdgeS004G036082P08AtanP2 = N3.frac (1754381079456693266152561400913559719331441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanP2_exact : (q11EdgeS004G036082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G036082P08AtanP2 = N3.frac (1754381079456693266152561400913559719331441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f963ae1f8f22c7d8
  have hBridge2 : q11EdgeS004G036082P08AtanP1 = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e030884dccdb833a
  have hBridge3 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge10 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1324530512844718600729 : Int) * (1324530512844718600729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1754381079456693266152561400913559719331441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P08AtanP1 * (q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (1754381079456693266152561400913559719331441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1754381079456693266152561400913559719331441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1754381079456693266152561400913559719331441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P08AtanP1 * (q11EdgeS004G036082P08AtanDown ^ 2)) = q11EdgeS004G036082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08AtanDown ^ 2) 1 q11EdgeS004G036082P08AtanP1 q11EdgeS004G036082P08AtanP2 q11EdgeS004G036082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c00b7fc3174df33 : q11EdgeS004G036082P08AtanP3 = N3.frac (2323731270897844944228094925801222966807607993823824812895220489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanP3_exact : (q11EdgeS004G036082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G036082P08AtanP3 = N3.frac (2323731270897844944228094925801222966807607993823824812895220489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c00b7fc3174df33
  have hBridge2 : q11EdgeS004G036082P08AtanP2 = N3.frac (1754381079456693266152561400913559719331441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f963ae1f8f22c7d8
  have hBridge3 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge10 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1754381079456693266152561400913559719331441 : Int) * (1324530512844718600729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2323731270897844944228094925801222966807607993823824812895220489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P08AtanP2 * (q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (2323731270897844944228094925801222966807607993823824812895220489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2323731270897844944228094925801222966807607993823824812895220489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2323731270897844944228094925801222966807607993823824812895220489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P08AtanP2 * (q11EdgeS004G036082P08AtanDown ^ 2)) = q11EdgeS004G036082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08AtanDown ^ 2) 2 q11EdgeS004G036082P08AtanP2 q11EdgeS004G036082P08AtanP3 q11EdgeS004G036082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2d7710946873027c : q11EdgeS004G036082P08AtanP4 = N3.frac (3077852971955632291298098437646059257184034165273424153916826766739741254760011136481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanP4_exact : (q11EdgeS004G036082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G036082P08AtanP4 = N3.frac (3077852971955632291298098437646059257184034165273424153916826766739741254760011136481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2d7710946873027c
  have hBridge2 : q11EdgeS004G036082P08AtanP3 = N3.frac (2323731270897844944228094925801222966807607993823824812895220489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c00b7fc3174df33
  have hBridge3 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge10 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2323731270897844944228094925801222966807607993823824812895220489 : Int) * (1324530512844718600729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3077852971955632291298098437646059257184034165273424153916826766739741254760011136481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P08AtanP3 * (q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (3077852971955632291298098437646059257184034165273424153916826766739741254760011136481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3077852971955632291298098437646059257184034165273424153916826766739741254760011136481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3077852971955632291298098437646059257184034165273424153916826766739741254760011136481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P08AtanP3 * (q11EdgeS004G036082P08AtanDown ^ 2)) = q11EdgeS004G036082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08AtanDown ^ 2) 3 q11EdgeS004G036082P08AtanP3 q11EdgeS004G036082P08AtanP4 q11EdgeS004G036082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a8f5aa4f2b50788d : q11EdgeS004G036082P08AtanP5 = N3.frac (4076710175405034935796759256017512777967188683444615595509717737752226685963087497765272126184687365094649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanP5_exact : (q11EdgeS004G036082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G036082P08AtanP5 = N3.frac (4076710175405034935796759256017512777967188683444615595509717737752226685963087497765272126184687365094649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8f5aa4f2b50788d
  have hBridge2 : q11EdgeS004G036082P08AtanP4 = N3.frac (3077852971955632291298098437646059257184034165273424153916826766739741254760011136481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2d7710946873027c
  have hBridge3 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge10 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3077852971955632291298098437646059257184034165273424153916826766739741254760011136481 : Int) * (1324530512844718600729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4076710175405034935796759256017512777967188683444615595509717737752226685963087497765272126184687365094649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P08AtanP4 * (q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (4076710175405034935796759256017512777967188683444615595509717737752226685963087497765272126184687365094649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4076710175405034935796759256017512777967188683444615595509717737752226685963087497765272126184687365094649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4076710175405034935796759256017512777967188683444615595509717737752226685963087497765272126184687365094649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P08AtanP4 * (q11EdgeS004G036082P08AtanDown ^ 2)) = q11EdgeS004G036082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08AtanDown ^ 2) 4 q11EdgeS004G036082P08AtanP4 q11EdgeS004G036082P08AtanP5 q11EdgeS004G036082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a329b3a02f4e9a87 : q11EdgeS004G036082P08AtanP6 = N3.frac (5399727019348513645834585927101214112243415213006823904116930749768698364454563800386586921971607147169382200899365859925399121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanP6_exact : (q11EdgeS004G036082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G036082P08AtanP6 = N3.frac (5399727019348513645834585927101214112243415213006823904116930749768698364454563800386586921971607147169382200899365859925399121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a329b3a02f4e9a87
  have hBridge2 : q11EdgeS004G036082P08AtanP5 = N3.frac (4076710175405034935796759256017512777967188683444615595509717737752226685963087497765272126184687365094649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8f5aa4f2b50788d
  have hBridge3 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-36394099973 : Int) * (-36394099973 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1324530512844718600729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P08AtanDown ^ 2) = (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanDown) := pow_two q11EdgeS004G036082P08AtanDown
  have hBridge10 : (q11EdgeS004G036082P08AtanDown ^ 2) = N3.frac (1324530512844718600729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4076710175405034935796759256017512777967188683444615595509717737752226685963087497765272126184687365094649 : Int) * (1324530512844718600729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5399727019348513645834585927101214112243415213006823904116930749768698364454563800386586921971607147169382200899365859925399121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P08AtanP5 * (q11EdgeS004G036082P08AtanDown ^ 2)) = N3.frac (5399727019348513645834585927101214112243415213006823904116930749768698364454563800386586921971607147169382200899365859925399121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5399727019348513645834585927101214112243415213006823904116930749768698364454563800386586921971607147169382200899365859925399121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5399727019348513645834585927101214112243415213006823904116930749768698364454563800386586921971607147169382200899365859925399121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P08AtanP5 * (q11EdgeS004G036082P08AtanDown ^ 2)) = q11EdgeS004G036082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P08AtanDown ^ 2) 5 q11EdgeS004G036082P08AtanP5 q11EdgeS004G036082P08AtanP6 q11EdgeS004G036082P08AtanP5_exact hBridge19
def q11EdgeS004G036082P08AtanSeries : QI := ⟨((-66439481677498999347848479823004794755182866236344790925954337726488317070030442704714431234140558312654430135569745867891325495115704980178069258416023055921 : Rat) / (585 * 2 ^ 520)), ((-66439481675672776428226985920429440389762586774803618128335452911654960729862203278494881405186490631298423888657235242844558840145821668747157517667814166991 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS004G036082P08AtanShifted : QI := ⟨((82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519 : Rat) / (55789947509765625 * 2 ^ 520)), ((16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS004G036082P08AtanPositive : QI := ⟨((82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519 : Rat) / (55789947509765625 * 2 ^ 520)), ((16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS004G036082P08AtanValue : QI := ⟨((473405120023 : Rat) / 1099511627776), ((473405120025 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ae6510d6585a383d : q11EdgeS004G036082P08AtanSeries.lo = N3.frac (-66439481677498999347848479823004794755182866236344790925954337726488317070030442704714431234140558312654430135569745867891325495115704980178069258416023055921) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60964fcf17c64fcf : q11EdgeS004G036082P08AtanSeries.hi = N3.frac (-66439481675672776428226985920429440389762586774803618128335452911654960729862203278494881405186490631298423888657235242844558840145821668747157517667814166991) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanSeries_exact : atser q11EdgeS004G036082P08AtanRatio = q11EdgeS004G036082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082P08AtanRatio q11EdgeS004G036082P08AtanDown q11EdgeS004G036082P08AtanUp q11EdgeS004G036082P08AtanH0 q11EdgeS004G036082P08AtanP6 q11EdgeS004G036082P08AtanSeries
    q11EdgeS004G036082P08AtanDown_exact q11EdgeS004G036082P08AtanUp_exact q11EdgeS004G036082P08AtanH0_exact q11EdgeS004G036082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P08AtanDown = N3.frac (-36394099973) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082P08AtanUp = N3.frac (-9098524993) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G036082P08AtanH0 = N3.frac (116158834689542941449774906957258462342189957830848179345622092569305080857260820902175781890093508149117840208462206355089) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a8a714d9010418b
  have hBridge7 : q11EdgeS004G036082P08AtanP6 = N3.frac (5399727019348513645834585927101214112243415213006823904116930749768698364454563800386586921971607147169382200899365859925399121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a329b3a02f4e9a87
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-36394099973 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36394099972 rfl
  have hBridge11 : q11EdgeS004G036082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (-36394099973 : Int) * (116158834689542941449774906957258462342189957830848179345622092569305080857260820902175781890093508149117840208462206355089 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (-4227496242438406228799593522149237716481917061052542862489604156844749543855998858849833459327506033897284868304612698679265003312597 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanH0) = N3.frac (-4227496242438406228799593522149237716481917061052542862489604156844749543855998858849833459327506033897284868304612698679265003312597) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G036082P08AtanDown) = N3.frac (36394099973) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-36394099973) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (36394099973 : Int) * (5399727019348513645834585927101214112243415213006823904116930749768698364454563800386586921971607147169382200899365859925399121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (196518204969079110955458635251980476490665296573119439097637743988999854902040984567376260486489020781563819784178291618428089931600323733 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G036082P08AtanDown) * q11EdgeS004G036082P08AtanP6) = N3.frac (196518204969079110955458635251980476490665296573119439097637743988999854902040984567376260486489020781563819784178291618428089931600323733) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (196518204969079110955458635251980476490665296573119439097637743988999854902040984567376260486489020781563819784178291618428089931600323733 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (196518204969079110955458635251980476490665296573119439097637743988999854902040984567376260486489020781563819784178291618428089931600323733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G036082P08AtanDown) * q11EdgeS004G036082P08AtanP6) / (13 : Rat)) = N3.frac (196518204969079110955458635251980476490665296573119439097637743988999854902040984567376260486489020781563819784178291618428089931600323733) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt33 : ((-4227496242438406228799593522149237716481917061052542862489604156844749543855998858849833459327506033897284868304612698679265003312597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (196518204969079110955458635251980476490665296573119439097637743988999854902040984567376260486489020781563819784178291618428089931600323733 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-66439481677498999347848479823004794755182866236344790925954337726488317070030442704714431234140558312654430135569745867891325495115704980178069258416023055921 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanH0) - (((-q11EdgeS004G036082P08AtanDown) * q11EdgeS004G036082P08AtanP6) / (13 : Rat))) = N3.frac (-66439481677498999347848479823004794755182866236344790925954337726488317070030442704714431234140558312654430135569745867891325495115704980178069258416023055921) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt38 : ((-4227496242438406228799593522149237716481917061052542862489604156844749543855998858849833459327506033897284868304612698679265003312597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (196518204969079110955458635251980476490665296573119439097637743988999854902040984567376260486489020781563819784178291618428089931600323733 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-66439481677498999330161841375787674769191589063666548041794461034907567551243045745704444292956869701590566691785733997550581714539658734519541164571993919951 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanH0) + (((-q11EdgeS004G036082P08AtanDown) * q11EdgeS004G036082P08AtanP6) / (13 : Rat))) = N3.frac (-66439481677498999330161841375787674769191589063666548041794461034907567551243045745704444292956869701590566691785733997550581714539658734519541164571993919951) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-9098524993 : Int) * 1099511627776 - (-36394099973 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G036082P08AtanUp - q11EdgeS004G036082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt48 : ((-66439481677498999330161841375787674769191589063666548041794461034907567551243045745704444292956869701590566691785733997550581714539658734519541164571993919951 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (-66439481675672776428226985920429440389762586774803618128335452911654960729862203278494881405186490631298423888657235242844558840145821668747157517667814166991 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanH0) + (((-q11EdgeS004G036082P08AtanDown) * q11EdgeS004G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P08AtanUp - q11EdgeS004G036082P08AtanDown)) = N3.frac (-66439481675672776428226985920429440389762586774803618128335452911654960729862203278494881405186490631298423888657235242844558840145821668747157517667814166991) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G036082P08AtanSeries.lo = N3.frac (-66439481677498999347848479823004794755182866236344790925954337726488317070030442704714431234140558312654430135569745867891325495115704980178069258416023055921) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae6510d6585a383d
  have hBridge53 : q11EdgeS004G036082P08AtanSeries.hi = N3.frac (-66439481675672776428226985920429440389762586774803618128335452911654960729862203278494881405186490631298423888657235242844558840145821668747157517667814166991) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60964fcf17c64fcf
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt56 : (-66439481677498999347848479823004794755182866236344790925954337726488317070030442704714431234140558312654430135569745867891325495115704980178069258416023055921 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (-66439481677498999347848479823004794755182866236344790925954337726488317070030442704714431234140558312654430135569745867891325495115704980178069258416023055921 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanH0) - (((-q11EdgeS004G036082P08AtanDown) * q11EdgeS004G036082P08AtanP6) / (13 : Rat))) = q11EdgeS004G036082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt60 : (-66439481675672776428226985920429440389762586774803618128335452911654960729862203278494881405186490631298423888657235242844558840145821668747157517667814166991 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (-66439481675672776428226985920429440389762586774803618128335452911654960729862203278494881405186490631298423888657235242844558840145821668747157517667814166991 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G036082P08AtanDown * q11EdgeS004G036082P08AtanH0) + (((-q11EdgeS004G036082P08AtanDown) * q11EdgeS004G036082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P08AtanUp - q11EdgeS004G036082P08AtanDown)) = q11EdgeS004G036082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4926380ce4866c76 : q11EdgeS004G036082P08AtanShifted.lo = N3.frac (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29409aac65fa3605 : q11EdgeS004G036082P08AtanShifted.hi = N3.frac (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanShifted_exact : atanS q11EdgeS004G036082P08AtanReduced = q11EdgeS004G036082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082P08AtanReduced q11EdgeS004G036082P08AtanRatio q11EdgeS004G036082P08AtanIndex q11EdgeS004G036082P08AtanSeries q11EdgeS004G036082P08AtanShifted
    q11EdgeS004G036082P08AtanIndex_exact q11EdgeS004G036082P08AtanRatio_exact q11EdgeS004G036082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082P08AtanSeries.lo = N3.frac (-66439481677498999347848479823004794755182866236344790925954337726488317070030442704714431234140558312654430135569745867891325495115704980178069258416023055921) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae6510d6585a383d
  have hBridge9 : q11EdgeS004G036082P08AtanSeries.hi = N3.frac (-66439481675672776428226985920429440389762586774803618128335452911654960729862203278494881405186490631298423888657235242844558840145821668747157517667814166991) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60964fcf17c64fcf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt13 : ((463647609000806116214 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (-66439481677498999347848479823004794755182866236344790925954337726488317070030442704714431234140558312654430135569745867891325495115704980178069258416023055921 : Int) * 1000000000000000000000) * (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) = (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G036082P08AtanSeries.lo) = N3.frac (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt17 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt18 : ((463647609000806116215 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (-66439481675672776428226985920429440389762586774803618128335452911654960729862203278494881405186490631298423888657235242844558840145821668747157517667814166991 : Int) * 1000000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653 : Int) * 1000000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G036082P08AtanSeries.hi) = N3.frac (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082P08AtanShifted.lo = N3.frac (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4926380ce4866c76
  have hBridge21 : q11EdgeS004G036082P08AtanShifted.hi = N3.frac (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29409aac65fa3605
  have hInt22 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt23 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt24 : (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G036082P08AtanSeries.lo) = q11EdgeS004G036082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt27 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt28 : (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G036082P08AtanSeries.hi) = q11EdgeS004G036082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_841addeeb60a8961 : q11EdgeS004G036082P08AtanPositive.lo = N3.frac (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73bc190ae69d937c : q11EdgeS004G036082P08AtanPositive.hi = N3.frac (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P08AtanPositive_exact : atanP q11EdgeS004G036082P08AtanMagnitude = q11EdgeS004G036082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082P08AtanMagnitude q11EdgeS004G036082P08AtanReduced q11EdgeS004G036082P08AtanShifted q11EdgeS004G036082P08AtanPositive
    q11EdgeS004G036082P08AtanReduced_exact q11EdgeS004G036082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P08AtanMagnitude = N3.frac (6096127328701843) (13272696875000000) := rfl
  have hInt5 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (6096127328701843 : Int) * 1 ≤ (1 : Int) * 13272696875000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7176569546298157 rfl
  have hBridge8 : q11EdgeS004G036082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P08AtanShifted.lo = N3.frac (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4926380ce4866c76
  have hBridge10 : q11EdgeS004G036082P08AtanShifted.hi = N3.frac (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29409aac65fa3605
  have hBridge11 : q11EdgeS004G036082P08AtanPositive.lo = N3.frac (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_841addeeb60a8961
  have hBridge12 : q11EdgeS004G036082P08AtanPositive.hi = N3.frac (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73bc190ae69d937c
  have hInt13 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt14 : (((55789947509765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt15 : (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) = (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G036082P08AtanShifted.lo = q11EdgeS004G036082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt18 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt19 : (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G036082P08AtanShifted.hi = q11EdgeS004G036082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G036082P08AtanValue_exact : atanI q11EdgeS004G036082P08AtanArgument = q11EdgeS004G036082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082P08AtanArgument q11EdgeS004G036082P08AtanMagnitude q11EdgeS004G036082P08AtanPositive q11EdgeS004G036082P08AtanValue
    q11EdgeS004G036082P08AtanMagnitude_exact q11EdgeS004G036082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P08AtanArgument = N3.frac (6096127328701843) (13272696875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt7 : (0 : Int) * 13272696875000000 ≤ (6096127328701843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6096127328701843 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P08AtanPositive.lo = N3.frac (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519) (((55789947509765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_841addeeb60a8961
  have hBridge10 : q11EdgeS004G036082P08AtanPositive.hi = N3.frac (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73bc190ae69d937c
  have hInt11 : 0 < ((55789947509765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 55789947509765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 55789947509765624)
  have hInt12 : (473405120023 : Int) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) ≤ (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 103908277943106455247339934975276446915804035788580280682883386729050840907404106053201474535733661047712860868523251620674082021015032004430839142929588274342755543489183744 rfl
  have hInt13 : (82449271400471930726088017615349534604435890463501854083894243385003159183496349803658054921989834816753799059037279795735945107455656408070359313138113019989718847022543519 : Int) * 1099511627776 < ((473405120023 : Int)+1) * ((55789947509765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87585072618817844148431662289138103488869523904939009501889158304572986182269355407469825865331732145614010152939012533365127486919263489188879721048907725657244456510816255 rfl
  have hBridge14 : (rdn q11EdgeS004G036082P08AtanPositive.lo) = N3.frac (473405120023) 1099511627776 := root129_rdn_cert (473405120023 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((473405120025 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20781656001646816094975081266777718867466821566752958398902137179873511414944742302497970754030986520060271215716225056890737344308970861777528379252611756961449042381897727 rfl
  have hInt17 : (16489854280129218583145411277932950852982753147732576022956945346009368889090629671196685928133049247831843775999006902185702697677728942869083801146873969797755664837460653 : Int) * 1099511627776 ≤ (473405120025 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17517014110738043784179238186105191213467890371950899638052371826851254002989949989636289326182092118605102988576227773917104557277888236946415393543087443038550957618102272 rfl
  have hBridge18 : (rup q11EdgeS004G036082P08AtanPositive.hi) = N3.frac (473405120025) 1099511627776 := root129_rup_cert (473405120025 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082P08AtanValue.lo = N3.frac (473405120023) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G036082P08AtanValue.hi = N3.frac (473405120025) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (473405120023 : Int) * 1099511627776 = (473405120023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082P08AtanPositive.lo) = q11EdgeS004G036082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (473405120025 : Int) * 1099511627776 = (473405120025 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082P08AtanPositive.hi) = q11EdgeS004G036082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082P08 : EV := ⟨⟨((6332153243 : Rat) / 274877906944), ((1583038311 : Rat) / 68719476736)⟩, ⟨((246114275567 : Rat) / 2199023255552), ((123057137785 : Rat) / 1099511627776)⟩, ⟨((473405120023 : Rat) / 1099511627776), ((473405120025 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G036082P08AtU_exact : edge q11EdgeS004G036082P08U q11EdgeS004G036082Y = q11EdgeS004G036082P08 := by
  refine q11Edge082_exact q11EdgeS004G036082P08U q11EdgeS004G036082Y q11EdgeS004G036082P08LogArgument q11EdgeS004G036082P08AtanArgument q11EdgeS004G036082P08LogValue q11EdgeS004G036082P08AtanValue q11EdgeS004G036082P08
    q11EdgeS004G036082P08LogArgument_exact q11EdgeS004G036082P08AtanArgument_exact q11EdgeS004G036082P08LogValue_exact q11EdgeS004G036082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P08U = N3.frac (6096127328701843) (13059213144222500) := rfl
  have hBridge5 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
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
  have hInt17 : 0 < (13059213144222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13059213144222499 rfl
  have hInt18 : (0 : Int) * 13059213144222500 ≤ (6096127328701843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6096127328701843 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082P08LogValue.lo = N3.frac (246114275567) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G036082P08LogValue.hi = N3.frac (123057137785) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (246114275567 : Int) * (2199023255552 : Int) = (246114275567 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.lo) = N3.frac (246114275567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (123057137785 : Int) * (1099511627776 : Int) = (123057137785 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.hi) = N3.frac (123057137785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082P08AtanValue.lo = N3.frac (473405120023) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G036082P08AtanValue.hi = N3.frac (473405120025) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((246114275567 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1952908979985 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1952908979985) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5743502680671126409969664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6096127328701843 : Int) * (-1952908979985 : Int) * (5743502680671126409969664000 : Int) = (-2381036360670759805463922471 : Int) * 13059213144222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2381036360670759805463922471) (5743502680671126409969664000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1540639131081310732288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (473405120023 : Int) * (1540639131081310732288 : Int) = (674180542611402578125 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082P08AtanValue.lo) = N3.frac (674180542611402578125) (1540639131081310732288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5743502680671126409969664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1540639131081310732288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5743502680671126409969664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2381036360670759805463922471 : Int) * 1540639131081310732288 + (674180542611402578125 : Int) * 5743502680671126409969664000) * (5743502680671126409969664000 : Int) = (132308702184549005786077529 : Int) * 5743502680671126409969664000 * 1540639131081310732288 := rfl
  have hBridge57 : ((q11EdgeS004G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P08AtanValue.lo)) = N3.frac (132308702184549005786077529) (5743502680671126409969664000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((123057137785 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-976454489991 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.hi) - (1 : Rat)) = N3.frac (-976454489991) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6096127328701843 : Int) * (-976454489991 : Int) * (14358756701677816024924160000 : Int) = (-5952590901667755322666753413 : Int) * 13059213144222500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5952590901667755322666753413) (14358756701677816024924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (473405120025 : Int) * (358968917541945400623104 : Int) = (157084066429120435546875 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082P08AtanValue.hi) = N3.frac (157084066429120435546875) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5952590901667755322666753413 : Int) * 358968917541945400623104 + (157084066429120435546875 : Int) * 14358756701677816024924160000) * (14358756701677816024924160000 : Int) = (330771755497062099208246587 : Int) * 14358756701677816024924160000 * 358968917541945400623104 := rfl
  have hBridge77 : ((q11EdgeS004G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P08AtanValue.hi)) = N3.frac (330771755497062099208246587) (14358756701677816024924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5743502680671126409969664000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (25328612972 : Int) * 5743502680671126409969664000 ≤ (132308702184549005786077529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5500018454883124632044437504 rfl
  have hInt80 : (132308702184549005786077529 : Int) * 1099511627776 < ((25328612972 : Int)+1) * 5743502680671126409969664000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243484225788001777925226495 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P08AtanValue.lo))) = N3.frac (25328612972) 1099511627776 := root129_rdn_cert (25328612972 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14358756701677816024924160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((25328612976 : Int)-1) * 14358756701677816024924160000 < (330771755497062099208246587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9914889447657803308190400511 rfl
  have hInt84 : (330771755497062099208246587 : Int) * 1099511627776 ≤ (25328612976 : Int) * 14358756701677816024924160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4443867254020012716733759488 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P08AtanValue.hi))) = N3.frac (25328612976) 1099511627776 := root129_rup_cert (25328612976 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082P08.g.lo = N3.frac (6332153243) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (25328612972 : Int) * 274877906944 = (6332153243 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P08AtanValue.lo))) = q11EdgeS004G036082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082P08.g.hi = N3.frac (1583038311) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25328612976 : Int) * 68719476736 = (1583038311 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P08AtanValue.hi))) = q11EdgeS004G036082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082P08.l.lo = N3.frac (246114275567) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (246114275567 : Int) * 2199023255552 = (246114275567 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.lo) = q11EdgeS004G036082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082P08.l.hi = N3.frac (123057137785) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (123057137785 : Int) * 1099511627776 = (123057137785 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P08LogValue.hi) = q11EdgeS004G036082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082P08.a.lo = N3.frac (473405120023) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (473405120023 : Int) * 1099511627776 = (473405120023 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G036082P08AtanValue.lo = q11EdgeS004G036082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082P08.a.hi = N3.frac (473405120025) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (473405120025 : Int) * 1099511627776 = (473405120025 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G036082P08AtanValue.hi = q11EdgeS004G036082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082P08_exact : edge (q11EdgeS004G036082X - pinnedEdge 8) q11EdgeS004G036082Y = q11EdgeS004G036082P08 := by
  rw [q11EdgeS004G036082P08U_exact]
  exact q11EdgeS004G036082P08AtU_exact

end Li2Lean.P0.Q11Data
end
