/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G006.Coordinates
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
def q11EdgeS004G006082E2U : Rat := ((276749445449462054161 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082E2LogArgument : Rat := ((781583414982728877182874519420625697413921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082E2AtanArgument : Rat := ((276749445449462054161 : Rat) / 839638707675000000000)
theorem q11EdgeS004G006082E2U_exact : q11EdgeS004G006082X - 2 = q11EdgeS004G006082E2U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 1 - (2 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (276749445449462054161 : Int) * 1357548392963695445000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082X - (2 : Rat)) = N3.frac (276749445449462054161) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082E2U = N3.frac (276749445449462054161) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276749445449462054161 : Int) * 1357548392963695445000 = (276749445449462054161 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X - (2 : Rat)) = q11EdgeS004G006082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082E2LogArgument_exact : q11EdgeS004G006082E2U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082E2LogArgument := by
  have hBridge1 : q11EdgeS004G006082E2U = N3.frac (276749445449462054161) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276749445449462054161 : Int) * (276749445449462054161 : Int) * (1842937639238312068403657790713748025000000 : Int) = (76590255556584773277249519420625697413921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082E2U * q11EdgeS004G006082E2U) = N3.frac (76590255556584773277249519420625697413921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2U ^ 2) = (q11EdgeS004G006082E2U * q11EdgeS004G006082E2U) := pow_two q11EdgeS004G006082E2U
  have hBridge8 : (q11EdgeS004G006082E2U ^ 2) = N3.frac (76590255556584773277249519420625697413921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((76590255556584773277249519420625697413921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (781583414982728877182874519420625697413921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082E2U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (781583414982728877182874519420625697413921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082E2LogArgument = N3.frac (781583414982728877182874519420625697413921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (781583414982728877182874519420625697413921 : Int) * 1842937639238312068403657790713748025000000 = (781583414982728877182874519420625697413921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082E2U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082E2AtanArgument_exact : q11EdgeS004G006082E2U / q11EdgeS004G006082Y = q11EdgeS004G006082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G006082E2U = N3.frac (276749445449462054161) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (276749445449462054161 : Int) * 271509678592739089 * (839638707675000000000 : Int) = (276749445449462054161 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082E2U / q11EdgeS004G006082Y) = N3.frac (276749445449462054161) (839638707675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082E2AtanArgument = N3.frac (276749445449462054161) (839638707675000000000) := rfl
  have hInt10 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (276749445449462054161 : Int) * 839638707675000000000 = (276749445449462054161 : Int) * 839638707675000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082E2U / q11EdgeS004G006082Y) = q11EdgeS004G006082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082E2LogK : Int := -1
def q11EdgeS004G006082E2LogDown : Rat := ((932598080969 : Rat) / 1099511627776)
def q11EdgeS004G006082E2LogUp : Rat := ((466299040485 : Rat) / 549755813888)
def q11EdgeS004G006082E2LogY : Rat := ((-166913546807 : Rat) / 2032109708745)
theorem q11EdgeS004G006082E2LogK_exact : logRed q11EdgeS004G006082E2LogArgument = q11EdgeS004G006082E2LogK := by
  have hBridge1 : q11EdgeS004G006082E2LogArgument = N3.frac (781583414982728877182874519420625697413921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (355382855451823423585057818002748813824481 : Int) * 781583414982728877182874519420625697413921 + (-150716627560522717818462186932356966919972 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082E2LogArgument.num = (781583414982728877182874519420625697413921 : Int) ∧ q11EdgeS004G006082E2LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (355382855451823423585057818002748813824481) (-150716627560522717818462186932356966919972) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 781583414982728877182874519420625697413921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (781583414982728877182874519420625697413921 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 781583414982728877182874519420625697413921 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1842937639238312068403657790713748025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1842937639238312068403657790713748025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1842937639238312068403657790713748025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (921468819619156034201828895356874012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (781583414982728877182874519420625697413921 : Int) * 2 * (921468819619156034201828895356874012500000 : Int) = (781583414982728877182874519420625697413921 : Int) * 1842937639238312068403657790713748025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G006082E2LogArgument / pow2z (-1 : Int)) = N3.frac (781583414982728877182874519420625697413921) (921468819619156034201828895356874012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (921468819619156034201828895356874012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921468819619156034201828895356874012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (781583414982728877182874519420625697413921 : Int) * 3 ≤ (4 : Int) * 921468819619156034201828895356874012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1341125033528437505258692023165618957758237 rfl
  have hBridge43 : (q11EdgeS004G006082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (921468819619156034201828895356874012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921468819619156034201828895356874012499999 rfl
  have hInt46 : (2 : Int) * 921468819619156034201828895356874012500000 ≤ (781583414982728877182874519420625697413921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501812605709874563144965767548129067241763 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (139 : Int) - 140 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G006082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 781583414982728877182874519420625697413921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G006082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G006082E2LogDown_exact : rdn (q11EdgeS004G006082E2LogArgument / pow2z q11EdgeS004G006082E2LogK) = q11EdgeS004G006082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G006082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G006082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G006082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G006082E2LogArgument = N3.frac (781583414982728877182874519420625697413921) (1842937639238312068403657790713748025000000) := rfl
  have hInt11 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (921468819619156034201828895356874012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (781583414982728877182874519420625697413921 : Int) * 2 * (921468819619156034201828895356874012500000 : Int) = (781583414982728877182874519420625697413921 : Int) * 1842937639238312068403657790713748025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082E2LogArgument / pow2z q11EdgeS004G006082E2LogK) = N3.frac (781583414982728877182874519420625697413921) (921468819619156034201828895356874012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (921468819619156034201828895356874012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (932598080969 : Int) * 921468819619156034201828895356874012500000 ≤ (781583414982728877182874519420625697413921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 790599749820990639012066531788594240169696 rfl
  have hInt19 : (781583414982728877182874519420625697413921 : Int) * 1099511627776 < ((932598080969 : Int)+1) * 921468819619156034201828895356874012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130869069798165395189762363568279772330303 rfl
  have hBridge20 : (rdn (q11EdgeS004G006082E2LogArgument / pow2z q11EdgeS004G006082E2LogK)) = N3.frac (932598080969) 1099511627776 := root129_rdn_cert (932598080969 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G006082E2LogDown = N3.frac (932598080969) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (932598080969 : Int) * 1099511627776 = (932598080969 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G006082E2LogArgument / pow2z q11EdgeS004G006082E2LogK)) = q11EdgeS004G006082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G006082E2LogUp_exact : rup (q11EdgeS004G006082E2LogArgument / pow2z q11EdgeS004G006082E2LogK) = q11EdgeS004G006082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G006082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G006082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G006082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G006082E2LogArgument = N3.frac (781583414982728877182874519420625697413921) (1842937639238312068403657790713748025000000) := rfl
  have hInt18 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (921468819619156034201828895356874012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (781583414982728877182874519420625697413921 : Int) * 2 * (921468819619156034201828895356874012500000 : Int) = (781583414982728877182874519420625697413921 : Int) * 1842937639238312068403657790713748025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G006082E2LogArgument / pow2z q11EdgeS004G006082E2LogK) = N3.frac (781583414982728877182874519420625697413921) (921468819619156034201828895356874012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (921468819619156034201828895356874012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((932598080970 : Int)-1) * 921468819619156034201828895356874012500000 < (781583414982728877182874519420625697413921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790599749820990639012066531788594240169695 rfl
  have hInt26 : (781583414982728877182874519420625697413921 : Int) * 1099511627776 ≤ (932598080970 : Int) * 921468819619156034201828895356874012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130869069798165395189762363568279772330304 rfl
  have hBridge27 : (rup (q11EdgeS004G006082E2LogArgument / pow2z q11EdgeS004G006082E2LogK)) = N3.frac (932598080970) 1099511627776 := root129_rup_cert (932598080970 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G006082E2LogUp = N3.frac (466299040485) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (932598080970 : Int) * 549755813888 = (466299040485 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G006082E2LogArgument / pow2z q11EdgeS004G006082E2LogK)) = q11EdgeS004G006082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G006082E2LogY_exact : logCoordinate q11EdgeS004G006082E2LogDown = q11EdgeS004G006082E2LogY := by
  have hBridge1 : q11EdgeS004G006082E2LogDown = N3.frac (932598080969) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((932598080969 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-166913546807 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082E2LogDown - (1 : Rat)) = N3.frac (-166913546807) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((932598080969 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2032109708745 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082E2LogDown + (1 : Rat)) = N3.frac (2032109708745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-166913546807 : Int) * 1099511627776 * (2032109708745 : Int) = (-166913546807 : Int) * 1099511627776 * (2032109708745 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082E2LogDown - (1 : Rat)) / (q11EdgeS004G006082E2LogDown + (1 : Rat))) = N3.frac (-166913546807) (2032109708745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082E2LogDown = ((q11EdgeS004G006082E2LogDown - (1 : Rat)) / (q11EdgeS004G006082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082E2LogDown = N3.frac (-166913546807) (2032109708745) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt23 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-166913546807 : Int) * 2032109708745 = (-166913546807 : Int) * 2032109708745 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082E2LogDown = q11EdgeS004G006082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082E2LogH0 : Rat := ((4412883726270799242236055569677792730071029998717949375316505991185737868581605907792850745808960662682743385594351623996908 : Rat) / 4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625)
def q11EdgeS004G006082E2LogH1 : Rat := ((356853810031043665375242780739577543325484932404693426399672170502039648463680955518745691440600467 : Rat) / 1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625)
def q11EdgeS004G006082E2LogH2 : Rat := ((51889941091366922125676980630006464889977522767694673348955521486532333408 : Rat) / 258198868677283441262218762009448881044678367230127374447081153520349015625)
def q11EdgeS004G006082E2LogH3 : Rat := ((62855821523118825545141415254560006691896856610269 : Rat) / 437681382441450018676157697281064268634110534599375)
def q11EdgeS004G006082E2LogH4 : Rat := ((1691663323744511453454908 : Rat) / 15141389517377525341408425)
def q11EdgeS004G006082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082E2LogP1 : Rat := ((27860132107692579895249 : Rat) / 4129469868375688729475025)
def q11EdgeS004G006082E2LogP2 : Rat := ((776186961058082994202058390230589115812772001 : Rat) / 17052521393822728000369780413547958518212098750625)
def q11EdgeS004G006082E2LogP3 : Rat := ((21624671275346628202822708565481180833226233600515905268948900123249 : Rat) / 70417873275622756707877844184395149375821372880943829394658496414640640625)
def q11EdgeS004G006082E2LogP4 : Rat := ((602466198516582046514326277930742458660438614407172035553377832249592758475336555609544001 : Rat) / 290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625)
def q11EdgeS004G006082E2LogP5 : Rat := ((16784787881091319222653226604216489634020887724443689687219721167176819770880961987256005326523418554557236351249 : Rat) / 1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625)
def q11EdgeS004G006082E2LogP6 : Rat := ((467626407766801567506490350778306796221018129972864488535328141833624127104883382590175247659620227001209366902480428195365967390316001 : Rat) / 4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625)
theorem q11EdgeS004G006082E2LogH6_exact : hsum (q11EdgeS004G006082E2LogY ^ 2) 6 0 = q11EdgeS004G006082E2LogH6 := by
  have hBridge1 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt2 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge6 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge8 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082E2LogH5_exact : hsum (q11EdgeS004G006082E2LogY ^ 2) 5 1 = q11EdgeS004G006082E2LogH5 := by
  have hBridge1 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt2 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge6 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge8 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27860132107692579895249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4129469868375688729475025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH6)) = q11EdgeS004G006082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 5 0 q11EdgeS004G006082E2LogH6 q11EdgeS004G006082E2LogH5 q11EdgeS004G006082E2LogH6_exact hBridge32
theorem q11EdgeS004G006082E2LogH4_exact : hsum (q11EdgeS004G006082E2LogY ^ 2) 4 2 = q11EdgeS004G006082E2LogH4 := by
  have hBridge1 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt2 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge6 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge8 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E2LogH4 = N3.frac (1691663323744511453454908) (15141389517377525341408425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45424168552132576024225275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27860132107692579895249 : Int) * (1 : Int) * (45424168552132576024225275 : Int) = (27860132107692579895249 : Int) * 4129469868375688729475025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH5) = N3.frac (27860132107692579895249) (45424168552132576024225275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45424168552132576024225275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15141389517377525341408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45424168552132576024225275 + (27860132107692579895249 : Int) * 9) * (15141389517377525341408425 : Int) = (1691663323744511453454908 : Int) * 9 * 45424168552132576024225275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH5)) = N3.frac (1691663323744511453454908) (15141389517377525341408425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15141389517377525341408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15141389517377525341408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1691663323744511453454908 : Int) * 15141389517377525341408425 = (1691663323744511453454908 : Int) * 15141389517377525341408425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH5)) = q11EdgeS004G006082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 4 1 q11EdgeS004G006082E2LogH5 q11EdgeS004G006082E2LogH4 q11EdgeS004G006082E2LogH5_exact hBridge32
theorem q11EdgeS004G006082E2LogH3_exact : hsum (q11EdgeS004G006082E2LogY ^ 2) 3 3 = q11EdgeS004G006082E2LogH3 := by
  have hBridge1 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt2 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge6 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge8 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E2LogH3 = N3.frac (62855821523118825545141415254560006691896856610269) (437681382441450018676157697281064268634110534599375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E2LogH4 = N3.frac (1691663323744511453454908) (15141389517377525341408425) := rfl
  have hInt19 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15141389517377525341408425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62525911777350002668022528183009181233444362085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27860132107692579895249 : Int) * (1691663323744511453454908 : Int) * (62525911777350002668022528183009181233444362085625 : Int) = (47129963681260411016983867364403636921784932092 : Int) * 4129469868375688729475025 * 15141389517377525341408425 := rfl
  have hBridge23 : ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH4) = N3.frac (47129963681260411016983867364403636921784932092) (62525911777350002668022528183009181233444362085625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62525911777350002668022528183009181233444362085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (437681382441450018676157697281064268634110534599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62525911777350002668022528183009181233444362085625 + (47129963681260411016983867364403636921784932092 : Int) * 7) * (437681382441450018676157697281064268634110534599375 : Int) = (62855821523118825545141415254560006691896856610269 : Int) * 7 * 62525911777350002668022528183009181233444362085625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH4)) = N3.frac (62855821523118825545141415254560006691896856610269) (437681382441450018676157697281064268634110534599375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (437681382441450018676157697281064268634110534599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (437681382441450018676157697281064268634110534599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62855821523118825545141415254560006691896856610269 : Int) * 437681382441450018676157697281064268634110534599375 = (62855821523118825545141415254560006691896856610269 : Int) * 437681382441450018676157697281064268634110534599375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH4)) = q11EdgeS004G006082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 3 2 q11EdgeS004G006082E2LogH4 q11EdgeS004G006082E2LogH3 q11EdgeS004G006082E2LogH4_exact hBridge32
theorem q11EdgeS004G006082E2LogH2_exact : hsum (q11EdgeS004G006082E2LogY ^ 2) 2 4 = q11EdgeS004G006082E2LogH2 := by
  have hBridge1 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt2 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge6 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge8 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E2LogH2 = N3.frac (51889941091366922125676980630006464889977522767694673348955521486532333408) (258198868677283441262218762009448881044678367230127374447081153520349015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E2LogH3 = N3.frac (62855821523118825545141415254560006691896856610269) (437681382441450018676157697281064268634110534599375) := rfl
  have hInt19 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (437681382441450018676157697281064268634110534599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258198868677283441262218762009448881044678367230127374447081153520349015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27860132107692579895249 : Int) * (62855821523118825545141415254560006691896856610269 : Int) * (258198868677283441262218762009448881044678367230127374447081153520349015625 : Int) = (250167355910233873233228228116688681041849321669198459539290782462530283 : Int) * 4129469868375688729475025 * 437681382441450018676157697281064268634110534599375 := rfl
  have hBridge23 : ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH3) = N3.frac (250167355910233873233228228116688681041849321669198459539290782462530283) (258198868677283441262218762009448881044678367230127374447081153520349015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258198868677283441262218762009448881044678367230127374447081153520349015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258198868677283441262218762009448881044678367230127374447081153520349015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 258198868677283441262218762009448881044678367230127374447081153520349015625 + (250167355910233873233228228116688681041849321669198459539290782462530283 : Int) * 5) * (258198868677283441262218762009448881044678367230127374447081153520349015625 : Int) = (51889941091366922125676980630006464889977522767694673348955521486532333408 : Int) * 5 * 258198868677283441262218762009448881044678367230127374447081153520349015625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH3)) = N3.frac (51889941091366922125676980630006464889977522767694673348955521486532333408) (258198868677283441262218762009448881044678367230127374447081153520349015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258198868677283441262218762009448881044678367230127374447081153520349015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258198868677283441262218762009448881044678367230127374447081153520349015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51889941091366922125676980630006464889977522767694673348955521486532333408 : Int) * 258198868677283441262218762009448881044678367230127374447081153520349015625 = (51889941091366922125676980630006464889977522767694673348955521486532333408 : Int) * 258198868677283441262218762009448881044678367230127374447081153520349015625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH3)) = q11EdgeS004G006082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 2 3 q11EdgeS004G006082E2LogH3 q11EdgeS004G006082E2LogH2 q11EdgeS004G006082E2LogH3_exact hBridge32
theorem q11EdgeS004G006082E2LogH1_exact : hsum (q11EdgeS004G006082E2LogY ^ 2) 1 5 = q11EdgeS004G006082E2LogH1 := by
  have hBridge1 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt2 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge6 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge8 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E2LogH1 = N3.frac (356853810031043665375242780739577543325484932404693426399672170502039648463680955518745691440600467) (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E2LogH2 = N3.frac (51889941091366922125676980630006464889977522767694673348955521486532333408) (258198868677283441262218762009448881044678367230127374447081153520349015625) := rfl
  have hInt19 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (258198868677283441262218762009448881044678367230127374447081153520349015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27860132107692579895249 : Int) * (51889941091366922125676980630006464889977522767694673348955521486532333408 : Int) * (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 : Int) = (1445660613865868137596877620824885103756771484048267300370527428511102717168552262891964183178592 : Int) * 4129469868375688729475025 * 258198868677283441262218762009448881044678367230127374447081153520349015625 := rfl
  have hBridge23 : ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH2) = N3.frac (1445660613865868137596877620824885103756771484048267300370527428511102717168552262891964183178592) (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 + (1445660613865868137596877620824885103756771484048267300370527428511102717168552262891964183178592 : Int) * 3) * (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 : Int) = (356853810031043665375242780739577543325484932404693426399672170502039648463680955518745691440600467 : Int) * 3 * 1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH2)) = N3.frac (356853810031043665375242780739577543325484932404693426399672170502039648463680955518745691440600467) (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (356853810031043665375242780739577543325484932404693426399672170502039648463680955518745691440600467 : Int) * 1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 = (356853810031043665375242780739577543325484932404693426399672170502039648463680955518745691440600467 : Int) * 1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH2)) = q11EdgeS004G006082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 1 4 q11EdgeS004G006082E2LogH2 q11EdgeS004G006082E2LogH1 q11EdgeS004G006082E2LogH2_exact hBridge32
theorem q11EdgeS004G006082E2LogH0_exact : hsum (q11EdgeS004G006082E2LogY ^ 2) 0 6 = q11EdgeS004G006082E2LogH0 := by
  have hBridge1 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt2 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge6 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge8 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E2LogH0 = N3.frac (4412883726270799242236055569677792730071029998717949375316505991185737868581605907792850745808960662682743385594351623996908) (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E2LogH1 = N3.frac (356853810031043665375242780739577543325484932404693426399672170502039648463680955518745691440600467) (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625) := rfl
  have hInt19 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27860132107692579895249 : Int) * (356853810031043665375242780739577543325484932404693426399672170502039648463680955518745691440600467 : Int) * (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 : Int) = (9941994290598308062810272365806396173781086406337601159926318470610096962204234099726066618426317273459695116340520481283 : Int) * 4129469868375688729475025 * 1066224448251533391712937709356257974665184482761935477297904929220585637239537209767561181772265625 := rfl
  have hBridge23 : ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH1) = N3.frac (9941994290598308062810272365806396173781086406337601159926318470610096962204234099726066618426317273459695116340520481283) (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 + (9941994290598308062810272365806396173781086406337601159926318470610096962204234099726066618426317273459695116340520481283 : Int) * 1) * (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 : Int) = (4412883726270799242236055569677792730071029998717949375316505991185737868581605907792850745808960662682743385594351623996908 : Int) * 1 * 4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH1)) = N3.frac (4412883726270799242236055569677792730071029998717949375316505991185737868581605907792850745808960662682743385594351623996908) (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4412883726270799242236055569677792730071029998717949375316505991185737868581605907792850745808960662682743385594351623996908 : Int) * 4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 = (4412883726270799242236055569677792730071029998717949375316505991185737868581605907792850745808960662682743385594351623996908 : Int) * 4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082E2LogY ^ 2) * q11EdgeS004G006082E2LogH1)) = q11EdgeS004G006082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 0 5 q11EdgeS004G006082E2LogH1 q11EdgeS004G006082E2LogH0 q11EdgeS004G006082E2LogH1_exact hBridge32
theorem q11EdgeS004G006082E2LogP0_exact : (q11EdgeS004G006082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082E2LogP0 := by
  have hBridge1 : q11EdgeS004G006082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082E2LogP1_exact : (q11EdgeS004G006082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082E2LogP1 := by
  have hBridge1 : q11EdgeS004G006082E2LogP1 = N3.frac (27860132107692579895249) (4129469868375688729475025) := rfl
  have hBridge2 : q11EdgeS004G006082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt4 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge8 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge10 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27860132107692579895249 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 1 * 4129469868375688729475025 := rfl
  have hBridge15 : (q11EdgeS004G006082E2LogP0 * (q11EdgeS004G006082E2LogY ^ 2)) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27860132107692579895249 : Int) * 4129469868375688729475025 = (27860132107692579895249 : Int) * 4129469868375688729475025 := rfl
  have hBridge19 : (q11EdgeS004G006082E2LogP0 * (q11EdgeS004G006082E2LogY ^ 2)) = q11EdgeS004G006082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 0 q11EdgeS004G006082E2LogP0 q11EdgeS004G006082E2LogP1 q11EdgeS004G006082E2LogP0_exact hBridge19
theorem q11EdgeS004G006082E2LogP2_exact : (q11EdgeS004G006082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082E2LogP2 := by
  have hBridge1 : q11EdgeS004G006082E2LogP2 = N3.frac (776186961058082994202058390230589115812772001) (17052521393822728000369780413547958518212098750625) := rfl
  have hBridge2 : q11EdgeS004G006082E2LogP1 = N3.frac (27860132107692579895249) (4129469868375688729475025) := rfl
  have hBridge3 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt4 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge8 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge10 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge9.trans hBridge8
  have hInt11 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17052521393822728000369780413547958518212098750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27860132107692579895249 : Int) * (27860132107692579895249 : Int) * (17052521393822728000369780413547958518212098750625 : Int) = (776186961058082994202058390230589115812772001 : Int) * 4129469868375688729475025 * 4129469868375688729475025 := rfl
  have hBridge15 : (q11EdgeS004G006082E2LogP1 * (q11EdgeS004G006082E2LogY ^ 2)) = N3.frac (776186961058082994202058390230589115812772001) (17052521393822728000369780413547958518212098750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17052521393822728000369780413547958518212098750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17052521393822728000369780413547958518212098750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (776186961058082994202058390230589115812772001 : Int) * 17052521393822728000369780413547958518212098750625 = (776186961058082994202058390230589115812772001 : Int) * 17052521393822728000369780413547958518212098750625 := rfl
  have hBridge19 : (q11EdgeS004G006082E2LogP1 * (q11EdgeS004G006082E2LogY ^ 2)) = q11EdgeS004G006082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 1 q11EdgeS004G006082E2LogP1 q11EdgeS004G006082E2LogP2 q11EdgeS004G006082E2LogP1_exact hBridge19
theorem q11EdgeS004G006082E2LogP3_exact : (q11EdgeS004G006082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082E2LogP3 := by
  have hBridge1 : q11EdgeS004G006082E2LogP3 = N3.frac (21624671275346628202822708565481180833226233600515905268948900123249) (70417873275622756707877844184395149375821372880943829394658496414640640625) := rfl
  have hBridge2 : q11EdgeS004G006082E2LogP2 = N3.frac (776186961058082994202058390230589115812772001) (17052521393822728000369780413547958518212098750625) := rfl
  have hBridge3 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt4 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge8 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge10 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge9.trans hBridge8
  have hInt11 : (17052521393822728000369780413547958518212098750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70417873275622756707877844184395149375821372880943829394658496414640640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (776186961058082994202058390230589115812772001 : Int) * (27860132107692579895249 : Int) * (70417873275622756707877844184395149375821372880943829394658496414640640625 : Int) = (21624671275346628202822708565481180833226233600515905268948900123249 : Int) * 17052521393822728000369780413547958518212098750625 * 4129469868375688729475025 := rfl
  have hBridge15 : (q11EdgeS004G006082E2LogP2 * (q11EdgeS004G006082E2LogY ^ 2)) = N3.frac (21624671275346628202822708565481180833226233600515905268948900123249) (70417873275622756707877844184395149375821372880943829394658496414640640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70417873275622756707877844184395149375821372880943829394658496414640640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70417873275622756707877844184395149375821372880943829394658496414640640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21624671275346628202822708565481180833226233600515905268948900123249 : Int) * 70417873275622756707877844184395149375821372880943829394658496414640640625 = (21624671275346628202822708565481180833226233600515905268948900123249 : Int) * 70417873275622756707877844184395149375821372880943829394658496414640640625 := rfl
  have hBridge19 : (q11EdgeS004G006082E2LogP2 * (q11EdgeS004G006082E2LogY ^ 2)) = q11EdgeS004G006082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 2 q11EdgeS004G006082E2LogP2 q11EdgeS004G006082E2LogP3 q11EdgeS004G006082E2LogP2_exact hBridge19
theorem q11EdgeS004G006082E2LogP4_exact : (q11EdgeS004G006082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082E2LogP4 := by
  have hBridge1 : q11EdgeS004G006082E2LogP4 = N3.frac (602466198516582046514326277930742458660438614407172035553377832249592758475336555609544001) (290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625) := rfl
  have hBridge2 : q11EdgeS004G006082E2LogP3 = N3.frac (21624671275346628202822708565481180833226233600515905268948900123249) (70417873275622756707877844184395149375821372880943829394658496414640640625) := rfl
  have hBridge3 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt4 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge8 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge10 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge9.trans hBridge8
  have hInt11 : (70417873275622756707877844184395149375821372880943829394658496414640640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21624671275346628202822708565481180833226233600515905268948900123249 : Int) * (27860132107692579895249 : Int) * (290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625 : Int) = (602466198516582046514326277930742458660438614407172035553377832249592758475336555609544001 : Int) * 70417873275622756707877844184395149375821372880943829394658496414640640625 * 4129469868375688729475025 := rfl
  have hBridge15 : (q11EdgeS004G006082E2LogP3 * (q11EdgeS004G006082E2LogY ^ 2)) = N3.frac (602466198516582046514326277930742458660438614407172035553377832249592758475336555609544001) (290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (602466198516582046514326277930742458660438614407172035553377832249592758475336555609544001 : Int) * 290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625 = (602466198516582046514326277930742458660438614407172035553377832249592758475336555609544001 : Int) * 290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625 := rfl
  have hBridge19 : (q11EdgeS004G006082E2LogP3 * (q11EdgeS004G006082E2LogY ^ 2)) = q11EdgeS004G006082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 3 q11EdgeS004G006082E2LogP3 q11EdgeS004G006082E2LogP4 q11EdgeS004G006082E2LogP3_exact hBridge19
theorem q11EdgeS004G006082E2LogP5_exact : (q11EdgeS004G006082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082E2LogP5 := by
  have hBridge1 : q11EdgeS004G006082E2LogP5 = N3.frac (16784787881091319222653226604216489634020887724443689687219721167176819770880961987256005326523418554557236351249) (1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625) := rfl
  have hBridge2 : q11EdgeS004G006082E2LogP4 = N3.frac (602466198516582046514326277930742458660438614407172035553377832249592758475336555609544001) (290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625) := rfl
  have hBridge3 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt4 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge8 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge10 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge9.trans hBridge8
  have hInt11 : (290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602466198516582046514326277930742458660438614407172035553377832249592758475336555609544001 : Int) * (27860132107692579895249 : Int) * (1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625 : Int) = (16784787881091319222653226604216489634020887724443689687219721167176819770880961987256005326523418554557236351249 : Int) * 290788485886781834103528466188070356726868495298709675626701344332886991974419239027516685937890625 * 4129469868375688729475025 := rfl
  have hBridge15 : (q11EdgeS004G006082E2LogP4 * (q11EdgeS004G006082E2LogY ^ 2)) = N3.frac (16784787881091319222653226604216489634020887724443689687219721167176819770880961987256005326523418554557236351249) (1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16784787881091319222653226604216489634020887724443689687219721167176819770880961987256005326523418554557236351249 : Int) * 1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625 = (16784787881091319222653226604216489634020887724443689687219721167176819770880961987256005326523418554557236351249 : Int) * 1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625 := rfl
  have hBridge19 : (q11EdgeS004G006082E2LogP4 * (q11EdgeS004G006082E2LogY ^ 2)) = q11EdgeS004G006082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 4 q11EdgeS004G006082E2LogP4 q11EdgeS004G006082E2LogP5 q11EdgeS004G006082E2LogP4_exact hBridge19
theorem q11EdgeS004G006082E2LogP6_exact : (q11EdgeS004G006082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082E2LogP6 := by
  have hBridge1 : q11EdgeS004G006082E2LogP6 = N3.frac (467626407766801567506490350778306796221018129972864488535328141833624127104883382590175247659620227001209366902480428195365967390316001) (4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625) := rfl
  have hBridge2 : q11EdgeS004G006082E2LogP5 = N3.frac (16784787881091319222653226604216489634020887724443689687219721167176819770880961987256005326523418554557236351249) (1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625) := rfl
  have hBridge3 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hInt4 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge8 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge10 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge9.trans hBridge8
  have hInt11 : (1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16784787881091319222653226604216489634020887724443689687219721167176819770880961987256005326523418554557236351249 : Int) * (27860132107692579895249 : Int) * (4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625 : Int) = (467626407766801567506490350778306796221018129972864488535328141833624127104883382590175247659620227001209366902480428195365967390316001 : Int) * 1200802290540054800229066899266905363790158794266803211133612638013216664987109547370852185233782094202531915584912119140625 * 4129469868375688729475025 := rfl
  have hBridge15 : (q11EdgeS004G006082E2LogP5 * (q11EdgeS004G006082E2LogY ^ 2)) = N3.frac (467626407766801567506490350778306796221018129972864488535328141833624127104883382590175247659620227001209366902480428195365967390316001) (4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467626407766801567506490350778306796221018129972864488535328141833624127104883382590175247659620227001209366902480428195365967390316001 : Int) * 4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625 = (467626407766801567506490350778306796221018129972864488535328141833624127104883382590175247659620227001209366902480428195365967390316001 : Int) * 4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625 := rfl
  have hBridge19 : (q11EdgeS004G006082E2LogP5 * (q11EdgeS004G006082E2LogY ^ 2)) = q11EdgeS004G006082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2LogY ^ 2) 5 q11EdgeS004G006082E2LogP5 q11EdgeS004G006082E2LogP6 q11EdgeS004G006082E2LogP5_exact hBridge19
def q11EdgeS004G006082E2LogPositive : QI := ⟨((-943154740417 : Rat) / 1099511627776), ((-943154740415 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082E2LogPositive_exact : logPos q11EdgeS004G006082E2LogArgument q11EdgeS004G006082E2LogK = q11EdgeS004G006082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082E2LogArgument q11EdgeS004G006082E2LogK q11EdgeS004G006082E2LogDown q11EdgeS004G006082E2LogUp q11EdgeS004G006082E2LogY q11EdgeS004G006082E2LogH0 q11EdgeS004G006082E2LogP6 q11EdgeS004G006082E2LogPositive
    q11EdgeS004G006082E2LogDown_exact q11EdgeS004G006082E2LogUp_exact q11EdgeS004G006082E2LogY_exact q11EdgeS004G006082E2LogH0_exact q11EdgeS004G006082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E2LogDown = N3.frac (932598080969) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082E2LogUp = N3.frac (466299040485) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G006082E2LogY = N3.frac (-166913546807) (2032109708745) := rfl
  have hBridge7 : q11EdgeS004G006082E2LogH0 = N3.frac (4412883726270799242236055569677792730071029998717949375316505991185737868581605907792850745808960662682743385594351623996908) (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625) := rfl
  have hBridge8 : q11EdgeS004G006082E2LogP6 = N3.frac (467626407766801567506490350778306796221018129972864488535328141833624127104883382590175247659620227001209366902480428195365967390316001) (4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (932598080969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 932598080968 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2032109708745 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2032109708744 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-166913546807 : Int) * 1 < (0 : Int) * 2032109708745 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166913546806 rfl
  have hBridge16 : q11EdgeS004G006082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G006082E2LogY) = N3.frac (166913546807) (2032109708745) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-166913546807) (2032109708745))
  have hInt18 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-166913546807 : Int) * (4412883726270799242236055569677792730071029998717949375316505991185737868581605907792850745808960662682743385594351623996908 : Int) * (8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625 : Int) = (-736570074398749624876267992672467306759155182125709593047948033199476587158328292389609719020548814650717826282572459306824367881272756 : Int) * 2032109708745 * 4402941731980200934173245297311986333897248912311611774156579672715127771619401673693124679190534345409283690478011103515625 := rfl
  have hBridge22 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0) = N3.frac (-736570074398749624876267992672467306759155182125709593047948033199476587158328292389609719020548814650717826282572459306824367881272756) (8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-736570074398749624876267992672467306759155182125709593047948033199476587158328292389609719020548814650717826282572459306824367881272756 : Int) * (8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625 : Int) = (-1473140148797499249752535985344934613518310364251419186095896066398953174316656584779219438041097629301435652565144918613648735762545512 : Int) * 1 * 8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0)) = N3.frac (-1473140148797499249752535985344934613518310364251419186095896066398953174316656584779219438041097629301435652565144918613648735762545512) (8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10076575423593503634330758172761390078941700856039395110878640796687149046834843901452818296063290457201277200059993859525653926847340727097554567099302978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166913546807 : Int) * (467626407766801567506490350778306796221018129972864488535328141833624127104883382590175247659620227001209366902480428195365967390316001 : Int) * (10076575423593503634330758172761390078941700856039395110878640796687149046834843901452818296063290457201277200059993859525653926847340727097554567099302978515625 : Int) = (78053182300973301778675547440928760311243120354421326447009608675050955545965469878241705098566837963410324908084003555988619938498345471434558807 : Int) * 2032109708745 * 4958676876661665631498384277831073573099406227569844113622583477190063380341986281725906953925880155544484256840799014665825641004860857910400390625 := rfl
  have hBridge32 : ((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) = N3.frac (78053182300973301778675547440928760311243120354421326447009608675050955545965469878241705098566837963410324908084003555988619938498345471434558807) (10076575423593503634330758172761390078941700856039395110878640796687149046834843901452818296063290457201277200059993859525653926847340727097554567099302978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2032109708745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-166913546807 : Int) * (-166913546807 : Int) * (4129469868375688729475025 : Int) = (27860132107692579895249 : Int) * 2032109708745 * 2032109708745 := rfl
  have hBridge37 : (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) = N3.frac (27860132107692579895249) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G006082E2LogY ^ 2) = (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogY) := pow_two q11EdgeS004G006082E2LogY
  have hBridge39 : (q11EdgeS004G006082E2LogY ^ 2) = N3.frac (27860132107692579895249) (4129469868375688729475025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4129469868375688729475025 - (27860132107692579895249 : Int) * 1) * (4129469868375688729475025 : Int) = (4101609736267996149579776 : Int) * 1 * 4129469868375688729475025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2)) = N3.frac (4101609736267996149579776) (4129469868375688729475025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10076575423593503634330758172761390078941700856039395110878640796687149046834843901452818296063290457201277200059993859525653926847340727097554567099302978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4129469868375688729475025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (10008592188107426758056669102571727780304160682491559605832601981323202339290034770604650718231082954369051196517770177028374493767934897093239164108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4101609736267996149579776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (78053182300973301778675547440928760311243120354421326447009608675050955545965469878241705098566837963410324908084003555988619938498345471434558807 : Int) * 4129469868375688729475025 * (10008592188107426758056669102571727780304160682491559605832601981323202339290034770604650718231082954369051196517770177028374493767934897093239164108800000000000 : Int) = (78053182300973301778675547440928760311243120354421326447009608675050955545965469878241705098566837963410324908084003555988619938498345471434558807 : Int) * 10076575423593503634330758172761390078941700856039395110878640796687149046834843901452818296063290457201277200059993859525653926847340727097554567099302978515625 * (4101609736267996149579776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2))) = N3.frac (78053182300973301778675547440928760311243120354421326447009608675050955545965469878241705098566837963410324908084003555988619938498345471434558807) (10008592188107426758056669102571727780304160682491559605832601981323202339290034770604650718231082954369051196517770177028374493767934897093239164108800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (10008592188107426758056669102571727780304160682491559605832601981323202339290034770604650718231082954369051196517770177028374493767934897093239164108800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5004296094053713379028334551285863890152080341245779802916300990661601169645017385302325359115541477184525598258885088514187246883967448546619582054400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (78053182300973301778675547440928760311243120354421326447009608675050955545965469878241705098566837963410324908084003555988619938498345471434558807 : Int) * (5004296094053713379028334551285863890152080341245779802916300990661601169645017385302325359115541477184525598258885088514187246883967448546619582054400000000000 : Int) = (78053182300973301778675547440928760311243120354421326447009608675050955545965469878241705098566837963410324908084003555988619938498345471434558807 : Int) * 1 * 10008592188107426758056669102571727780304160682491559605832601981323202339290034770604650718231082954369051196517770177028374493767934897093239164108800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2)))) = N3.frac (78053182300973301778675547440928760311243120354421326447009608675050955545965469878241705098566837963410324908084003555988619938498345471434558807) (5004296094053713379028334551285863890152080341245779802916300990661601169645017385302325359115541477184525598258885088514187246883967448546619582054400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G006082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G006082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G006082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G006082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((466299040485 : Int) * 1099511627776 - (932598080969 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G006082E2LogUp - q11EdgeS004G006082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (932598080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (932598080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (932598080969 : Int) = (1 : Int) * 1099511627776 * (932598080969 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G006082E2LogUp - q11EdgeS004G006082E2LogDown) / q11EdgeS004G006082E2LogDown) = N3.frac (1) (932598080969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5004296094053713379028334551285863890152080341245779802916300990661601169645017385302325359115541477184525598258885088514187246883967448546619582054400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11009451406918169433862336012828900558334576750740715566415862179455522573219038247665115790054191249805956316169547194731211943144728386802563080519680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1473140148797499249752535985344934613518310364251419186095896066398953174316656584779219438041097629301435652565144918613648735762545512 : Int) * 5004296094053713379028334551285863890152080341245779802916300990661601169645017385302325359115541477184525598258885088514187246883967448546619582054400000000000 - (78053182300973301778675547440928760311243120354421326447009608675050955545965469878241705098566837963410324908084003555988619938498345471434558807 : Int) * 8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625) * (11009451406918169433862336012828900558334576750740715566415862179455522573219038247665115790054191249805956316169547194731211943144728386802563080519680000000000 : Int) = (-1812673793158703967873103722520240556555666509513399519245224523414791651295806846474100625359357586907377551633791954701187557949243313919724421483646818458969 : Int) * 8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625 * 5004296094053713379028334551285863890152080341245779802916300990661601169645017385302325359115541477184525598258885088514187246883967448546619582054400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2))))) = N3.frac (-1812673793158703967873103722520240556555666509513399519245224523414791651295806846474100625359357586907377551633791954701187557949243313919724421483646818458969) (11009451406918169433862336012828900558334576750740715566415862179455522573219038247665115790054191249805956316169547194731211943144728386802563080519680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G006082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11009451406918169433862336012828900558334576750740715566415862179455522573219038247665115790054191249805956316169547194731211943144728386802563080519680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1812673793158703967873103722520240556555666509513399519245224523414791651295806846474100625359357586907377551633791954701187557949243313919724421483646818458969 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 11009451406918169433862336012828900558334576750740715566415862179455522573219038247665115790054191249805956316169547194731211943144728386802563080519680000000000) * (537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000 : Int) = (-461125195086706849428037512083751583329368506904897312634280329047875983187860994149674567943657816210827312780773746900536450919192114157430771387778570154219944621013 : Int) * 11009451406918169433862336012828900558334576750740715566415862179455522573219038247665115790054191249805956316169547194731211943144728386802563080519680000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2))))) + ((q11EdgeS004G006082E2LogK : Rat) * L2.hi)) = N3.frac (-461125195086706849428037512083751583329368506904897312634280329047875983187860994149674567943657816210827312780773746900536450919192114157430771387778570154219944621013) (537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5004296094053713379028334551285863890152080341245779802916300990661601169645017385302325359115541477184525598258885088514187246883967448546619582054400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1473140148797499249752535985344934613518310364251419186095896066398953174316656584779219438041097629301435652565144918613648735762545512 : Int) * 5004296094053713379028334551285863890152080341245779802916300990661601169645017385302325359115541477184525598258885088514187246883967448546619582054400000000000 + (78053182300973301778675547440928760311243120354421326447009608675050955545965469878241705098566837963410324908084003555988619938498345471434558807 : Int) * 8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625) * (55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000 : Int) = (-9063368965791802669354897199962071920734632114840150247578325347892124045088183111348491886459466617024719287733764746357959941667984819959975143817862532001091 : Int) * 8947260640595491972449370418492101480373358807954317447062839836746525719340963212119701120338848311010578708076349873392012764306640625 * 5004296094053713379028334551285863890152080341245779802916300990661601169645017385302325359115541477184525598258885088514187246883967448546619582054400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2))))) = N3.frac (-9063368965791802669354897199962071920734632114840150247578325347892124045088183111348491886459466617024719287733764746357959941667984819959975143817862532001091) (55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (932598080969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9063368965791802669354897199962071920734632114840150247578325347892124045088183111348491886459466617024719287733764746357959941667984819959975143817862532001091 : Int) * 932598080969 + (1 : Int) * 55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000) * (55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000 : Int) = (-9063368965732776966688433484654499831447136317859644501223375196574921446653809007786980495735585820123625019930994408164723174266094359169736560624262532001091 : Int) * 55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000 * 932598080969 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2))))) + ((q11EdgeS004G006082E2LogUp - q11EdgeS004G006082E2LogDown) / q11EdgeS004G006082E2LogDown)) = N3.frac (-9063368965732776966688433484654499831447136317859644501223375196574921446653809007786980495735585820123625019930994408164723174266094359169736560624262532001091) (55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G006082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9063368965732776966688433484654499831447136317859644501223375196574921446653809007786980495735585820123625019930994408164723174266094359169736560624262532001091 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000) * (537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000 : Int) = (-461125195086113657311512781761668636078386984348535031405819193264157815339645129545369878061555303460323520620732376572506720479143579524593451011707327944964409314347 : Int) * 55047257034590847169311680064144502791672883753703577832079310897277612866095191238325578950270956249029781580847735973656059715723641934012815402598400000000000 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2))))) + ((q11EdgeS004G006082E2LogUp - q11EdgeS004G006082E2LogDown) / q11EdgeS004G006082E2LogDown)) + ((q11EdgeS004G006082E2LogK : Rat) * L2.lo)) = N3.frac (-461125195086113657311512781761668636078386984348535031405819193264157815339645129545369878061555303460323520620732376572506720479143579524593451011707327944964409314347) (537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-943154740417 : Int) * 537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000 ≤ (-461125195086706849428037512083751583329368506904897312634280329047875983187860994149674567943657816210827312780773746900536450919192114157430771387778570154219944621013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355484875427644221311691422491642523545997196257961750957613469303289664136732083017675021277348809500614612489119500404474483116422690519536130555817334225420955942912 rfl
  have hInt115 : (-461125195086706849428037512083751583329368506904897312634280329047875983187860994149674567943657816210827312780773746900536450919192114157430771387778570154219944621013 : Int) * 1099511627776 < ((-943154740417 : Int)+1) * 537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182085994050782020576117953134768636528933309149299751308786051177937024008728768919098210658890997618816848261346671213260475044941000242307769860182665774579044057087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2))))) + ((q11EdgeS004G006082E2LogK : Rat) * L2.hi))) = N3.frac (-943154740417) 1099511627776 := root129_rdn_cert (-943154740417 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-943154740415 : Int)-1) * 537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000 < (-461125195086113657311512781761668636078386984348535031405819193264157815339645129545369878061555303460323520620732376572506720479143579524593451011707327944964409314347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470135635573214884016728137683469643115819229524692593800938157238275564497542940022313112947328484329057344612249323847000619549531627853796231380729372395993959497727 rfl
  have hInt119 : (-461125195086113657311512781761668636078386984348535031405819193264157815339645129545369878061555303460323520620732376572506720479143579524593451011707327944964409314347 : Int) * 1099511627776 ≤ (-943154740415 : Int) * 537570869478426241887809375626411160074930505407261502266399520481226688145460851936773231936239807119431460750466171617734958161363690761843900416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67435233905211357871081237942941516959111275882568908465461363242951123647917911914460118988911322790374116138216847770734338611832062908047669035270627604006040502272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2))))) + ((q11EdgeS004G006082E2LogUp - q11EdgeS004G006082E2LogDown) / q11EdgeS004G006082E2LogDown)) + ((q11EdgeS004G006082E2LogK : Rat) * L2.lo))) = N3.frac (-943154740415) 1099511627776 := root129_rup_cert (-943154740415 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G006082E2LogPositive.lo = N3.frac (-943154740417) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G006082E2LogPositive.hi = N3.frac (-943154740415) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-943154740417 : Int) * 1099511627776 = (-943154740417 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2))))) + ((q11EdgeS004G006082E2LogK : Rat) * L2.hi))) = q11EdgeS004G006082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-943154740415 : Int) * 1099511627776 = (-943154740415 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G006082E2LogY * q11EdgeS004G006082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082E2LogY) * q11EdgeS004G006082E2LogP6) / ((1 : Rat) - (q11EdgeS004G006082E2LogY ^ 2))))) + ((q11EdgeS004G006082E2LogUp - q11EdgeS004G006082E2LogDown) / q11EdgeS004G006082E2LogDown)) + ((q11EdgeS004G006082E2LogK : Rat) * L2.lo))) = q11EdgeS004G006082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G006082E2LogValue : QI := ⟨((-943154740417 : Rat) / 1099511627776), ((-943154740415 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082E2LogValue_exact : logI q11EdgeS004G006082E2LogArgument = q11EdgeS004G006082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082E2LogArgument q11EdgeS004G006082E2LogK q11EdgeS004G006082E2LogPositive q11EdgeS004G006082E2LogValue q11EdgeS004G006082E2LogK_exact q11EdgeS004G006082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E2LogArgument = N3.frac (781583414982728877182874519420625697413921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (781583414982728877182874519420625697413921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781583414982728877182874519420625697413920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082E2LogPositive.lo = N3.frac (-943154740417) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G006082E2LogPositive.hi = N3.frac (-943154740415) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G006082E2LogValue.lo = N3.frac (-943154740417) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G006082E2LogValue.hi = N3.frac (-943154740415) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-943154740417 : Int) * 1099511627776 = (-943154740417 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G006082E2LogPositive.lo = q11EdgeS004G006082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-943154740415 : Int) * 1099511627776 = (-943154740415 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G006082E2LogPositive.hi = q11EdgeS004G006082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082E2AtanMagnitude : Rat := ((276749445449462054161 : Rat) / 839638707675000000000)
def q11EdgeS004G006082E2AtanReduced : Rat := ((276749445449462054161 : Rat) / 839638707675000000000)
def q11EdgeS004G006082E2AtanRatio : Rat := ((267359074122848216644 : Rat) / 3635304276149462054161)
def q11EdgeS004G006082E2AtanDown : Rat := ((2526992829 : Rat) / 34359738368)
def q11EdgeS004G006082E2AtanUp : Rat := ((80863770529 : Rat) / 1099511627776)
def q11EdgeS004G006082E2AtanIndex : Nat := 1
theorem q11EdgeS004G006082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082E2AtanArgument = q11EdgeS004G006082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082E2AtanArgument = N3.frac (276749445449462054161) (839638707675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (0 : Int) * 839638707675000000000 ≤ (276749445449462054161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276749445449462054161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082E2AtanMagnitude = N3.frac (276749445449462054161) (839638707675000000000) := rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (276749445449462054161 : Int) * 839638707675000000000 = (276749445449462054161 : Int) * 839638707675000000000 := rfl
  have hBridge11 : q11EdgeS004G006082E2AtanArgument = q11EdgeS004G006082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082E2AtanMagnitude = q11EdgeS004G006082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G006082E2AtanMagnitude = N3.frac (276749445449462054161) (839638707675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (276749445449462054161 : Int) * 1 ≤ (1 : Int) * 839638707675000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562889262225537945839 rfl
  have hBridge6 : q11EdgeS004G006082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082E2AtanReduced = N3.frac (276749445449462054161) (839638707675000000000) := rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (276749445449462054161 : Int) * 839638707675000000000 = (276749445449462054161 : Int) * 839638707675000000000 := rfl
  have hBridge11 : q11EdgeS004G006082E2AtanMagnitude = q11EdgeS004G006082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082E2AtanIndex_exact : atIdx q11EdgeS004G006082E2AtanReduced = q11EdgeS004G006082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G006082E2AtanReduced = N3.frac (276749445449462054161) (839638707675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt12 : (1 : Int) * 839638707675000000000 ≤ (276749445449462054161 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1374356855920696433288 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (276749445449462054161 : Int) * 8 < (3 : Int) * 839638707675000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304920559429303566711 rfl
  have hBridge25 : q11EdgeS004G006082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G006082E2AtanIndex]
theorem q11EdgeS004G006082E2AtanRatio_exact : (q11EdgeS004G006082E2AtanReduced - (q11EdgeS004G006082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082E2AtanReduced * ((q11EdgeS004G006082E2AtanIndex : Rat) / 4)) = q11EdgeS004G006082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G006082E2AtanReduced = N3.frac (276749445449462054161) (839638707675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G006082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G006082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276749445449462054161 : Int) * 4 - (1 : Int) * 839638707675000000000) * (839638707675000000000 : Int) = (66839768530712054161 : Int) * 839638707675000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G006082E2AtanReduced - ((q11EdgeS004G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (66839768530712054161) (839638707675000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3358554830700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276749445449462054161 : Int) * (1 : Int) * (3358554830700000000000 : Int) = (276749445449462054161 : Int) * 839638707675000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G006082E2AtanReduced * ((q11EdgeS004G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (276749445449462054161) (3358554830700000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3358554830700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3358554830700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3358554830700000000000 + (276749445449462054161 : Int) * 1) * (3358554830700000000000 : Int) = (3635304276149462054161 : Int) * 1 * 3358554830700000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082E2AtanReduced * ((q11EdgeS004G006082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3635304276149462054161) (3358554830700000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3358554830700000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3635304276149462054161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3635304276149462054161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (66839768530712054161 : Int) * 3358554830700000000000 * (3635304276149462054161 : Int) = (267359074122848216644 : Int) * 839638707675000000000 * (3635304276149462054161 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082E2AtanReduced - ((q11EdgeS004G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082E2AtanReduced * ((q11EdgeS004G006082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (267359074122848216644) (3635304276149462054161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082E2AtanRatio = N3.frac (267359074122848216644) (3635304276149462054161) := rfl
  have hInt35 : (3635304276149462054161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3635304276149462054161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (267359074122848216644 : Int) * 3635304276149462054161 = (267359074122848216644 : Int) * 3635304276149462054161 := rfl
  have hBridge38 : ((q11EdgeS004G006082E2AtanReduced - ((q11EdgeS004G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082E2AtanReduced * ((q11EdgeS004G006082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082E2AtanDown_exact : rdn q11EdgeS004G006082E2AtanRatio = q11EdgeS004G006082E2AtanDown := by
  have hBridge1 : q11EdgeS004G006082E2AtanRatio = N3.frac (267359074122848216644) (3635304276149462054161) := rfl
  have hInt2 : 0 < (3635304276149462054161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80863770528 : Int) * 3635304276149462054161 ≤ (267359074122848216644 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3489839097304524336736 rfl
  have hInt4 : (267359074122848216644 : Int) * 1099511627776 < ((80863770528 : Int)+1) * 3635304276149462054161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145465178844937717424 rfl
  have hBridge5 : (rdn q11EdgeS004G006082E2AtanRatio) = N3.frac (80863770528) 1099511627776 := root129_rdn_cert (80863770528 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80863770528 : Int) * 34359738368 = (2526992829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082E2AtanRatio) = q11EdgeS004G006082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082E2AtanUp_exact : rup q11EdgeS004G006082E2AtanRatio = q11EdgeS004G006082E2AtanUp := by
  have hBridge1 : q11EdgeS004G006082E2AtanRatio = N3.frac (267359074122848216644) (3635304276149462054161) := rfl
  have hInt2 : 0 < (3635304276149462054161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80863770529 : Int)-1) * 3635304276149462054161 < (267359074122848216644 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3489839097304524336735 rfl
  have hInt4 : (267359074122848216644 : Int) * 1099511627776 ≤ (80863770529 : Int) * 3635304276149462054161 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145465178844937717425 rfl
  have hBridge5 : (rup q11EdgeS004G006082E2AtanRatio) = N3.frac (80863770529) 1099511627776 := root129_rup_cert (80863770529 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082E2AtanUp = N3.frac (80863770529) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80863770529 : Int) * 1099511627776 = (80863770529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082E2AtanRatio) = q11EdgeS004G006082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082E2AtanH0 : Rat := ((881410102100578433253795957411889357929543289128724245748534720298146465880207745454346952983156812559946853 : Rat) / (385 * 2 ^ 350))
def q11EdgeS004G006082E2AtanH1 : Rat := ((745509586406162774109422552829575129467859876899703467114638061410999370271797876218121 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS004G006082E2AtanH2 : Rat := ((126216381549877396935593547881706650409827316563584525182342279893 : Rat) / (385 * 2 ^ 210))
def q11EdgeS004G006082E2AtanH3 : Rat := ((15267548325393634849686904133378128602109751 : Rat) / (77 * 2 ^ 140))
def q11EdgeS004G006082E2AtanH4 : Rat := ((12929036593071167528495 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G006082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082E2AtanP1 : Rat := ((6385692757817423241 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G006082E2AtanP2 : Rat := ((40777071997241888388582511628926944081 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G006082E2AtanP3 : Rat := ((260389853337787177010449553473262442551823373299916786521 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G006082E2AtanP4 : Rat := ((1662769600668248568481993288928218537430424104658873584652235773065300934561 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G006082E2AtanP5 : Rat := ((10617935796906203759645598540673694811758546409781036088927187984895106289366687469246181532201 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G006082E2AtanP6 : Rat := ((67802875721274315848172054338325673030377390178259672024750080835670931852383219117541603168628389503083087283441 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G006082E2AtanH6_exact : hsum (-q11EdgeS004G006082E2AtanDown ^ 2) 6 0 = q11EdgeS004G006082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge8 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (-6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082E2AtanH5_exact : hsum (-q11EdgeS004G006082E2AtanDown ^ 2) 5 1 = q11EdgeS004G006082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge8 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (-6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6385692757817423241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH6)) = q11EdgeS004G006082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E2AtanDown ^ 2) 5 0 q11EdgeS004G006082E2AtanH6 q11EdgeS004G006082E2AtanH5 q11EdgeS004G006082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7734c6ff6a044ed6 : q11EdgeS004G006082E2AtanH4 = N3.frac (12929036593071167528495) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanH4_exact : hsum (-q11EdgeS004G006082E2AtanDown ^ 2) 4 2 = q11EdgeS004G006082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge8 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (-6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E2AtanH4 = N3.frac (12929036593071167528495) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_7734c6ff6a044ed6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6385692757817423241 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-6385692757817423241 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH5) = N3.frac (-6385692757817423241) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-6385692757817423241 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12929036593071167528495 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH5)) = N3.frac (12929036593071167528495) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12929036593071167528495 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12929036593071167528495 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH5)) = q11EdgeS004G006082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E2AtanDown ^ 2) 4 1 q11EdgeS004G006082E2AtanH5 q11EdgeS004G006082E2AtanH4 q11EdgeS004G006082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1d5a42debf7040c9 : q11EdgeS004G006082E2AtanH3 = N3.frac (15267548325393634849686904133378128602109751) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanH3_exact : hsum (-q11EdgeS004G006082E2AtanDown ^ 2) 3 3 = q11EdgeS004G006082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge8 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (-6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E2AtanH3 = N3.frac (15267548325393634849686904133378128602109751) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_1d5a42debf7040c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E2AtanH4 = N3.frac (12929036593071167528495) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_7734c6ff6a044ed6
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6385692757817423241 : Int) * (12929036593071167528495 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-9173428370881222874128882723945704750255 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH4) = N3.frac (-9173428370881222874128882723945704750255) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-9173428370881222874128882723945704750255 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15267548325393634849686904133378128602109751 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH4)) = N3.frac (15267548325393634849686904133378128602109751) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15267548325393634849686904133378128602109751 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15267548325393634849686904133378128602109751 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH4)) = q11EdgeS004G006082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E2AtanDown ^ 2) 3 2 q11EdgeS004G006082E2AtanH4 q11EdgeS004G006082E2AtanH3 q11EdgeS004G006082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_833859187acf81f9 : q11EdgeS004G006082E2AtanH2 = N3.frac (126216381549877396935593547881706650409827316563584525182342279893) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanH2_exact : hsum (-q11EdgeS004G006082E2AtanDown ^ 2) 2 4 = q11EdgeS004G006082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge8 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (-6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E2AtanH2 = N3.frac (126216381549877396935593547881706650409827316563584525182342279893) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_833859187acf81f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E2AtanH3 = N3.frac (15267548325393634849686904133378128602109751) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_1d5a42debf7040c9
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6385692757817423241 : Int) * (15267548325393634849686904133378128602109751 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-97493872771093662067815835041867694768669018040224859100122991 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH3) = N3.frac (-97493872771093662067815835041867694768669018040224859100122991) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-97493872771093662067815835041867694768669018040224859100122991 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126216381549877396935593547881706650409827316563584525182342279893 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH3)) = N3.frac (126216381549877396935593547881706650409827316563584525182342279893) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126216381549877396935593547881706650409827316563584525182342279893 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126216381549877396935593547881706650409827316563584525182342279893 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH3)) = q11EdgeS004G006082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E2AtanDown ^ 2) 2 3 q11EdgeS004G006082E2AtanH3 q11EdgeS004G006082E2AtanH2 q11EdgeS004G006082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b700632be3936a65 : q11EdgeS004G006082E2AtanH1 = N3.frac (745509586406162774109422552829575129467859876899703467114638061410999370271797876218121) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanH1_exact : hsum (-q11EdgeS004G006082E2AtanDown ^ 2) 1 5 = q11EdgeS004G006082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge8 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (-6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E2AtanH1 = N3.frac (745509586406162774109422552829575129467859876899703467114638061410999370271797876218121) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b700632be3936a65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E2AtanH2 = N3.frac (126216381549877396935593547881706650409827316563584525182342279893) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_833859187acf81f9
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6385692757817423241 : Int) * (126216381549877396935593547881706650409827316563584525182342279893 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-805979033580972731523427099159883196488918711790082855769905446159593177402465193213 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH2) = N3.frac (-805979033580972731523427099159883196488918711790082855769905446159593177402465193213) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-805979033580972731523427099159883196488918711790082855769905446159593177402465193213 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (745509586406162774109422552829575129467859876899703467114638061410999370271797876218121 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH2)) = N3.frac (745509586406162774109422552829575129467859876899703467114638061410999370271797876218121) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (745509586406162774109422552829575129467859876899703467114638061410999370271797876218121 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (745509586406162774109422552829575129467859876899703467114638061410999370271797876218121 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH2)) = q11EdgeS004G006082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E2AtanDown ^ 2) 1 4 q11EdgeS004G006082E2AtanH2 q11EdgeS004G006082E2AtanH1 q11EdgeS004G006082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_868b3045e32185b6 : q11EdgeS004G006082E2AtanH0 = N3.frac (881410102100578433253795957411889357929543289128724245748534720298146465880207745454346952983156812559946853) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanH0_exact : hsum (-q11EdgeS004G006082E2AtanDown ^ 2) 0 6 = q11EdgeS004G006082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge8 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (-6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E2AtanH0 = N3.frac (881410102100578433253795957411889357929543289128724245748534720298146465880207745454346952983156812559946853) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_868b3045e32185b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E2AtanH1 = N3.frac (745509586406162774109422552829575129467859876899703467114638061410999370271797876218121) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b700632be3936a65
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6385692757817423241 : Int) * (745509586406162774109422552829575129467859876899703467114638061410999370271797876218121 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-1586865055599098716370087279414114277134231701063986890436982865818841413858905652610189964241576763583387 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH1) = N3.frac (-1586865055599098716370087279414114277134231701063986890436982865818841413858905652610189964241576763583387) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-1586865055599098716370087279414114277134231701063986890436982865818841413858905652610189964241576763583387 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (881410102100578433253795957411889357929543289128724245748534720298146465880207745454346952983156812559946853 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH1)) = N3.frac (881410102100578433253795957411889357929543289128724245748534720298146465880207745454346952983156812559946853) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (881410102100578433253795957411889357929543289128724245748534720298146465880207745454346952983156812559946853 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (881410102100578433253795957411889357929543289128724245748534720298146465880207745454346952983156812559946853 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082E2AtanDown ^ 2)) * q11EdgeS004G006082E2AtanH1)) = q11EdgeS004G006082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E2AtanDown ^ 2) 0 5 q11EdgeS004G006082E2AtanH1 q11EdgeS004G006082E2AtanH0 q11EdgeS004G006082E2AtanH1_exact hBridge33
theorem q11EdgeS004G006082E2AtanP0_exact : (q11EdgeS004G006082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G006082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8f6515caf9543983 : q11EdgeS004G006082E2AtanP1 = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanP1_exact : (q11EdgeS004G006082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G006082E2AtanP1 = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_8f6515caf9543983
  have hBridge2 : q11EdgeS004G006082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge10 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6385692757817423241 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E2AtanP0 * (q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6385692757817423241 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (6385692757817423241 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E2AtanP0 * (q11EdgeS004G006082E2AtanDown ^ 2)) = q11EdgeS004G006082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2AtanDown ^ 2) 0 q11EdgeS004G006082E2AtanP0 q11EdgeS004G006082E2AtanP1 q11EdgeS004G006082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6541f1b5ef69066 : q11EdgeS004G006082E2AtanP2 = N3.frac (40777071997241888388582511628926944081) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanP2_exact : (q11EdgeS004G006082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G006082E2AtanP2 = N3.frac (40777071997241888388582511628926944081) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_c6541f1b5ef69066
  have hBridge2 : q11EdgeS004G006082E2AtanP1 = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_8f6515caf9543983
  have hBridge3 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge10 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6385692757817423241 : Int) * (6385692757817423241 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (40777071997241888388582511628926944081 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E2AtanP1 * (q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (40777071997241888388582511628926944081) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40777071997241888388582511628926944081 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (40777071997241888388582511628926944081 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E2AtanP1 * (q11EdgeS004G006082E2AtanDown ^ 2)) = q11EdgeS004G006082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2AtanDown ^ 2) 1 q11EdgeS004G006082E2AtanP1 q11EdgeS004G006082E2AtanP2 q11EdgeS004G006082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0dae1fe4cc2ca6eb : q11EdgeS004G006082E2AtanP3 = N3.frac (260389853337787177010449553473262442551823373299916786521) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanP3_exact : (q11EdgeS004G006082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G006082E2AtanP3 = N3.frac (260389853337787177010449553473262442551823373299916786521) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_0dae1fe4cc2ca6eb
  have hBridge2 : q11EdgeS004G006082E2AtanP2 = N3.frac (40777071997241888388582511628926944081) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_c6541f1b5ef69066
  have hBridge3 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge10 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40777071997241888388582511628926944081 : Int) * (6385692757817423241 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (260389853337787177010449553473262442551823373299916786521 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E2AtanP2 * (q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (260389853337787177010449553473262442551823373299916786521) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260389853337787177010449553473262442551823373299916786521 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (260389853337787177010449553473262442551823373299916786521 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E2AtanP2 * (q11EdgeS004G006082E2AtanDown ^ 2)) = q11EdgeS004G006082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2AtanDown ^ 2) 2 q11EdgeS004G006082E2AtanP2 q11EdgeS004G006082E2AtanP3 q11EdgeS004G006082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_401f829133cf2639 : q11EdgeS004G006082E2AtanP4 = N3.frac (1662769600668248568481993288928218537430424104658873584652235773065300934561) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanP4_exact : (q11EdgeS004G006082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G006082E2AtanP4 = N3.frac (1662769600668248568481993288928218537430424104658873584652235773065300934561) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_401f829133cf2639
  have hBridge2 : q11EdgeS004G006082E2AtanP3 = N3.frac (260389853337787177010449553473262442551823373299916786521) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_0dae1fe4cc2ca6eb
  have hBridge3 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge10 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260389853337787177010449553473262442551823373299916786521 : Int) * (6385692757817423241 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (1662769600668248568481993288928218537430424104658873584652235773065300934561 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E2AtanP3 * (q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (1662769600668248568481993288928218537430424104658873584652235773065300934561) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1662769600668248568481993288928218537430424104658873584652235773065300934561 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (1662769600668248568481993288928218537430424104658873584652235773065300934561 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E2AtanP3 * (q11EdgeS004G006082E2AtanDown ^ 2)) = q11EdgeS004G006082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2AtanDown ^ 2) 3 q11EdgeS004G006082E2AtanP3 q11EdgeS004G006082E2AtanP4 q11EdgeS004G006082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5958294d4e2a770a : q11EdgeS004G006082E2AtanP5 = N3.frac (10617935796906203759645598540673694811758546409781036088927187984895106289366687469246181532201) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanP5_exact : (q11EdgeS004G006082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G006082E2AtanP5 = N3.frac (10617935796906203759645598540673694811758546409781036088927187984895106289366687469246181532201) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_5958294d4e2a770a
  have hBridge2 : q11EdgeS004G006082E2AtanP4 = N3.frac (1662769600668248568481993288928218537430424104658873584652235773065300934561) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_401f829133cf2639
  have hBridge3 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge10 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1662769600668248568481993288928218537430424104658873584652235773065300934561 : Int) * (6385692757817423241 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (10617935796906203759645598540673694811758546409781036088927187984895106289366687469246181532201 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E2AtanP4 * (q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (10617935796906203759645598540673694811758546409781036088927187984895106289366687469246181532201) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10617935796906203759645598540673694811758546409781036088927187984895106289366687469246181532201 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (10617935796906203759645598540673694811758546409781036088927187984895106289366687469246181532201 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E2AtanP4 * (q11EdgeS004G006082E2AtanDown ^ 2)) = q11EdgeS004G006082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2AtanDown ^ 2) 4 q11EdgeS004G006082E2AtanP4 q11EdgeS004G006082E2AtanP5 q11EdgeS004G006082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44b7f836b957ccb2 : q11EdgeS004G006082E2AtanP6 = N3.frac (67802875721274315848172054338325673030377390178259672024750080835670931852383219117541603168628389503083087283441) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanP6_exact : (q11EdgeS004G006082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G006082E2AtanP6 = N3.frac (67802875721274315848172054338325673030377390178259672024750080835670931852383219117541603168628389503083087283441) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_44b7f836b957ccb2
  have hBridge2 : q11EdgeS004G006082E2AtanP5 = N3.frac (10617935796906203759645598540673694811758546409781036088927187984895106289366687469246181532201) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_5958294d4e2a770a
  have hBridge3 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2526992829 : Int) * (2526992829 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6385692757817423241 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E2AtanDown ^ 2) = (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanDown) := pow_two q11EdgeS004G006082E2AtanDown
  have hBridge10 : (q11EdgeS004G006082E2AtanDown ^ 2) = N3.frac (6385692757817423241) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10617935796906203759645598540673694811758546409781036088927187984895106289366687469246181532201 : Int) * (6385692757817423241 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (67802875721274315848172054338325673030377390178259672024750080835670931852383219117541603168628389503083087283441 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E2AtanP5 * (q11EdgeS004G006082E2AtanDown ^ 2)) = N3.frac (67802875721274315848172054338325673030377390178259672024750080835670931852383219117541603168628389503083087283441) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67802875721274315848172054338325673030377390178259672024750080835670931852383219117541603168628389503083087283441 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (67802875721274315848172054338325673030377390178259672024750080835670931852383219117541603168628389503083087283441 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E2AtanP5 * (q11EdgeS004G006082E2AtanDown ^ 2)) = q11EdgeS004G006082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E2AtanDown ^ 2) 5 q11EdgeS004G006082E2AtanP5 q11EdgeS004G006082E2AtanP6 q11EdgeS004G006082E2AtanP5_exact hBridge19
def q11EdgeS004G006082E2AtanSeries : QI := ⟨((34184173343282066266772612900906908597874302797285962164626412608104929625778182072483744186871654579520919335330493475697104916776347135379 : Rat) / (5005 * 2 ^ 455)), ((34184173343705697092401562356906609083924652019674654399741040760289084985213664859875964621923681667068292076881145194341732337143418032749 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS004G006082E2AtanShifted : QI := ⟨((14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523 : Rat) / (477313995361328125 * 2 ^ 455)), ((14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS004G006082E2AtanPositive : QI := ⟨((14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523 : Rat) / (477313995361328125 * 2 ^ 455)), ((14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS004G006082E2AtanValue : QI := ⟨((350075336053 : Rat) / 1099511627776), ((350075336055 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6a887dfe713a0865 : q11EdgeS004G006082E2AtanSeries.lo = N3.frac (34184173343282066266772612900906908597874302797285962164626412608104929625778182072483744186871654579520919335330493475697104916776347135379) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44753a42ce7224bb : q11EdgeS004G006082E2AtanSeries.hi = N3.frac (34184173343705697092401562356906609083924652019674654399741040760289084985213664859875964621923681667068292076881145194341732337143418032749) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanSeries_exact : atser q11EdgeS004G006082E2AtanRatio = q11EdgeS004G006082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082E2AtanRatio q11EdgeS004G006082E2AtanDown q11EdgeS004G006082E2AtanUp q11EdgeS004G006082E2AtanH0 q11EdgeS004G006082E2AtanP6 q11EdgeS004G006082E2AtanSeries
    q11EdgeS004G006082E2AtanDown_exact q11EdgeS004G006082E2AtanUp_exact q11EdgeS004G006082E2AtanH0_exact q11EdgeS004G006082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E2AtanDown = N3.frac (2526992829) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G006082E2AtanUp = N3.frac (80863770529) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082E2AtanH0 = N3.frac (881410102100578433253795957411889357929543289128724245748534720298146465880207745454346952983156812559946853) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_868b3045e32185b6
  have hBridge7 : q11EdgeS004G006082E2AtanP6 = N3.frac (67802875721274315848172054338325673030377390178259672024750080835670931852383219117541603168628389503083087283441) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_44b7f836b957ccb2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (2526992829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2526992829 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G006082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (2526992829 : Int) * (881410102100578433253795957411889357929543289128724245748534720298146465880207745454346952983156812559946853 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (2227317007416319537584397521409033806829370178873359826924980975450936861270978145793392097066437423121482830152117137 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanH0) = N3.frac (2227317007416319537584397521409033806829370178873359826924980975450936861270978145793392097066437423121482830152117137) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2526992829 : Int) * (67802875721274315848172054338325673030377390178259672024750080835670931852383219117541603168628389503083087283441 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (171337380733238398890211834071147315614362364144197222906435364788910772194720081269963339316287618040109834956436497444589 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanP6) = N3.frac (171337380733238398890211834071147315614362364144197222906435364788910772194720081269963339316287618040109834956436497444589) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (171337380733238398890211834071147315614362364144197222906435364788910772194720081269963339316287618040109834956436497444589 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (171337380733238398890211834071147315614362364144197222906435364788910772194720081269963339316287618040109834956436497444589 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanP6) / (13 : Rat)) = N3.frac (171337380733238398890211834071147315614362364144197222906435364788910772194720081269963339316287618040109834956436497444589) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((2227317007416319537584397521409033806829370178873359826924980975450936861270978145793392097066437423121482830152117137 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (171337380733238398890211834071147315614362364144197222906435364788910772194720081269963339316287618040109834956436497444589 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (34184173343282066266772612900906908597874302797285962164626412608104929625778182072483744186871654579520919335330493475697104916776347135379 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanH0) - ((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanP6) / (13 : Rat))) = N3.frac (34184173343282066266772612900906908597874302797285962164626412608104929625778182072483744186871654579520919335330493475697104916776347135379) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((2227317007416319537584397521409033806829370178873359826924980975450936861270978145793392097066437423121482830152117137 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (171337380733238398890211834071147315614362364144197222906435364788910772194720081269963339316287618040109834956436497444589 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (34184173343282198196555777494474054060986537580718985223646803639966567581009069533778334121334232451292192876796384360270021372879379468909 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanH0) + ((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanP6) / (13 : Rat))) = N3.frac (34184173343282198196555777494474054060986537580718985223646803639966567581009069533778334121334232451292192876796384360270021372879379468909) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((80863770529 : Int) * 34359738368 - (2526992829 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS004G006082E2AtanUp - q11EdgeS004G006082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((34184173343282198196555777494474054060986537580718985223646803639966567581009069533778334121334232451292192876796384360270021372879379468909 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (34184173343705697092401562356906609083924652019674654399741040760289084985213664859875964621923681667068292076881145194341732337143418032749 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanH0) + ((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G006082E2AtanUp - q11EdgeS004G006082E2AtanDown)) = N3.frac (34184173343705697092401562356906609083924652019674654399741040760289084985213664859875964621923681667068292076881145194341732337143418032749) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G006082E2AtanSeries.lo = N3.frac (34184173343282066266772612900906908597874302797285962164626412608104929625778182072483744186871654579520919335330493475697104916776347135379) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6a887dfe713a0865
  have hBridge52 : q11EdgeS004G006082E2AtanSeries.hi = N3.frac (34184173343705697092401562356906609083924652019674654399741040760289084985213664859875964621923681667068292076881145194341732337143418032749) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_44753a42ce7224bb
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (34184173343282066266772612900906908597874302797285962164626412608104929625778182072483744186871654579520919335330493475697104916776347135379 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (34184173343282066266772612900906908597874302797285962164626412608104929625778182072483744186871654579520919335330493475697104916776347135379 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanH0) - ((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanP6) / (13 : Rat))) = q11EdgeS004G006082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (34184173343705697092401562356906609083924652019674654399741040760289084985213664859875964621923681667068292076881145194341732337143418032749 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (34184173343705697092401562356906609083924652019674654399741040760289084985213664859875964621923681667068292076881145194341732337143418032749 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanH0) + ((q11EdgeS004G006082E2AtanDown * q11EdgeS004G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G006082E2AtanUp - q11EdgeS004G006082E2AtanDown)) = q11EdgeS004G006082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f64fa3766b1ad353 : q11EdgeS004G006082E2AtanShifted.lo = N3.frac (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b62e11d1607461f4 : q11EdgeS004G006082E2AtanShifted.hi = N3.frac (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanShifted_exact : atanS q11EdgeS004G006082E2AtanReduced = q11EdgeS004G006082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082E2AtanReduced q11EdgeS004G006082E2AtanRatio q11EdgeS004G006082E2AtanIndex q11EdgeS004G006082E2AtanSeries q11EdgeS004G006082E2AtanShifted
    q11EdgeS004G006082E2AtanIndex_exact q11EdgeS004G006082E2AtanRatio_exact q11EdgeS004G006082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082E2AtanSeries.lo = N3.frac (34184173343282066266772612900906908597874302797285962164626412608104929625778182072483744186871654579520919335330493475697104916776347135379) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_6a887dfe713a0865
  have hBridge9 : q11EdgeS004G006082E2AtanSeries.hi = N3.frac (34184173343705697092401562356906609083924652019674654399741040760289084985213664859875964621923681667068292076881145194341732337143418032749) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_44753a42ce7224bb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (34184173343282066266772612900906908597874302797285962164626412608104929625778182072483744186871654579520919335330493475697104916776347135379 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G006082E2AtanSeries.lo) = N3.frac (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (34184173343705697092401562356906609083924652019674654399741040760289084985213664859875964621923681667068292076881145194341732337143418032749 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G006082E2AtanSeries.hi) = N3.frac (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082E2AtanShifted.lo = N3.frac (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f64fa3766b1ad353
  have hBridge21 : q11EdgeS004G006082E2AtanShifted.hi = N3.frac (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b62e11d1607461f4
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G006082E2AtanSeries.lo) = q11EdgeS004G006082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G006082E2AtanSeries.hi) = q11EdgeS004G006082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1a439a7c79e1e961 : q11EdgeS004G006082E2AtanPositive.lo = N3.frac (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a16dd5d8d7be98ef : q11EdgeS004G006082E2AtanPositive.hi = N3.frac (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E2AtanPositive_exact : atanP q11EdgeS004G006082E2AtanMagnitude = q11EdgeS004G006082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082E2AtanMagnitude q11EdgeS004G006082E2AtanReduced q11EdgeS004G006082E2AtanShifted q11EdgeS004G006082E2AtanPositive
    q11EdgeS004G006082E2AtanReduced_exact q11EdgeS004G006082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E2AtanMagnitude = N3.frac (276749445449462054161) (839638707675000000000) := rfl
  have hInt5 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (276749445449462054161 : Int) * 1 ≤ (1 : Int) * 839638707675000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 562889262225537945839 rfl
  have hBridge8 : q11EdgeS004G006082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082E2AtanShifted.lo = N3.frac (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f64fa3766b1ad353
  have hBridge10 : q11EdgeS004G006082E2AtanShifted.hi = N3.frac (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_b62e11d1607461f4
  have hBridge11 : q11EdgeS004G006082E2AtanPositive.lo = N3.frac (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1a439a7c79e1e961
  have hBridge12 : q11EdgeS004G006082E2AtanPositive.hi = N3.frac (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a16dd5d8d7be98ef
  have hInt13 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G006082E2AtanShifted.lo = q11EdgeS004G006082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G006082E2AtanShifted.hi = q11EdgeS004G006082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G006082E2AtanValue_exact : atanI q11EdgeS004G006082E2AtanArgument = q11EdgeS004G006082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082E2AtanArgument q11EdgeS004G006082E2AtanMagnitude q11EdgeS004G006082E2AtanPositive q11EdgeS004G006082E2AtanValue
    q11EdgeS004G006082E2AtanMagnitude_exact q11EdgeS004G006082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E2AtanArgument = N3.frac (276749445449462054161) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (0 : Int) * 839638707675000000000 ≤ (276749445449462054161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276749445449462054161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082E2AtanPositive.lo = N3.frac (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1a439a7c79e1e961
  have hBridge10 : q11EdgeS004G006082E2AtanPositive.hi = N3.frac (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a16dd5d8d7be98ef
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (350075336053 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8477769276707215138254725478661779160967503100828320636901952352513940060747672952434778342918974281259913334359434197928450992392658229785195883788238848 rfl
  have hInt13 : (14138843372475474518567391521592384138929644247179750895079880693281204275205327605150711253643710467740473749276725563345836409018411022769945166355487523 : Int) * 1099511627776 < ((350075336053 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35929308544331755652753156094573849433270473098390757631028448610609834805067227026173451745244925201547904300398405408484399119316525770214804116211761151 rfl
  have hBridge14 : (rdn q11EdgeS004G006082E2AtanPositive.lo) = N3.frac (350075336053) 1099511627776 := root129_rdn_cert (350075336053 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((350075336055 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8491603214790571664253169579404837532741545316063210949675469219745248765472426169293777094350792069328571575395814974539275131196218219002932558525628415 rfl
  have hInt17 : (14138843372515875102460236043750546797885541276194284384773642686194031027268406537893630216325095658584700091574201635650211220577205771632467216676562141 : Int) * 1099511627776 ≤ (350075336055 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35915474606248399126754711993830791061496430883155867318254931743378526100342473809314452993813107413479246059362024631873574980512965780997067441474371584 rfl
  have hBridge18 : (rup q11EdgeS004G006082E2AtanPositive.hi) = N3.frac (350075336055) 1099511627776 := root129_rup_cert (350075336055 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082E2AtanValue.lo = N3.frac (350075336053) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G006082E2AtanValue.hi = N3.frac (350075336055) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (350075336053 : Int) * 1099511627776 = (350075336053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082E2AtanPositive.lo) = q11EdgeS004G006082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (350075336055 : Int) * 1099511627776 = (350075336055 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082E2AtanPositive.hi) = q11EdgeS004G006082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082E2 : EV := ⟨⟨((-103761462149 : Rat) / 1099511627776), ((-103761462147 : Rat) / 1099511627776)⟩, ⟨((-943154740417 : Rat) / 2199023255552), ((-943154740415 : Rat) / 2199023255552)⟩, ⟨((350075336053 : Rat) / 1099511627776), ((350075336055 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G006082E2AtU_exact : edge q11EdgeS004G006082E2U q11EdgeS004G006082Y = q11EdgeS004G006082E2 := by
  refine q11Edge082_exact q11EdgeS004G006082E2U q11EdgeS004G006082Y q11EdgeS004G006082E2LogArgument q11EdgeS004G006082E2AtanArgument q11EdgeS004G006082E2LogValue q11EdgeS004G006082E2AtanValue q11EdgeS004G006082E2
    q11EdgeS004G006082E2LogArgument_exact q11EdgeS004G006082E2AtanArgument_exact q11EdgeS004G006082E2LogValue_exact q11EdgeS004G006082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E2U = N3.frac (276749445449462054161) (1357548392963695445000) := rfl
  have hBridge5 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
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
  have hInt17 : 0 < (1357548392963695445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357548392963695444999 rfl
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (276749445449462054161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276749445449462054161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082E2LogValue.lo = N3.frac (-943154740417) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G006082E2LogValue.hi = N3.frac (-943154740415) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-943154740417 : Int) * (2199023255552 : Int) = (-943154740417 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.lo) = N3.frac (-943154740417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-943154740415 : Int) * (2199023255552 : Int) = (-943154740415 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.hi) = N3.frac (-943154740415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082E2AtanValue.lo = N3.frac (350075336053) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G006082E2AtanValue.hi = N3.frac (350075336055) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-943154740417 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3142177995969 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3142177995969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (276749445449462054161 : Int) * (-3142177995969 : Int) * (2985280486664411367208533360640000 : Int) = (-869596017887922763812721117677009 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.lo) - (1 : Rat))) = N3.frac (-869596017887922763812721117677009) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (350075336053 : Int) * (4664500760413142761263333376 : Int) = (918552508601350797833671875 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082E2AtanValue.lo) = N3.frac (918552508601350797833671875) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-869596017887922763812721117677009 : Int) * 4664500760413142761263333376 + (918552508601350797833671875 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (-281722412383058253199171117677009 : Int) * 2985280486664411367208533360640000 * 4664500760413142761263333376 := rfl
  have hBridge57 : ((q11EdgeS004G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E2AtanValue.lo)) = N3.frac (-281722412383058253199171117677009) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-943154740415 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3142177995967 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3142177995967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (276749445449462054161 : Int) * (-3142177995967 : Int) * (2985280486664411367208533360640000 : Int) = (-869596017887369264921822193568687 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.hi) - (1 : Rat))) = N3.frac (-869596017887369264921822193568687) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (350075336055 : Int) * (4664500760413142761263333376 : Int) = (918552508606598539756640625 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082E2AtanValue.hi) = N3.frac (918552508606598539756640625) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-869596017887369264921822193568687 : Int) * 4664500760413142761263333376 + (918552508606598539756640625 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (-281722412379146199477572193568687 : Int) * 2985280486664411367208533360640000 * 4664500760413142761263333376 := rfl
  have hBridge77 : ((q11EdgeS004G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E2AtanValue.hi)) = N3.frac (-281722412379146199477572193568687) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-103761462149 : Int) * 2985280486664411367208533360640000 ≤ (-281722412383058253199171117677009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 899700123921778958837713014358016 rfl
  have hInt80 : (-281722412383058253199171117677009 : Int) * 1099511627776 < ((-103761462149 : Int)+1) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2085580362742632408370820346281983 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E2AtanValue.lo))) = N3.frac (-103761462149) 1099511627776 := root129_rdn_cert (-103761462149 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-103761462147 : Int)-1) * 2985280486664411367208533360640000 < (-281722412379146199477572193568687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2215768192639759367380591221669887 rfl
  have hInt84 : (-281722412379146199477572193568687 : Int) * 1099511627776 ≤ (-103761462147 : Int) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 769512294024651999827942138970112 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E2AtanValue.hi))) = N3.frac (-103761462147) 1099511627776 := root129_rup_cert (-103761462147 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082E2.g.lo = N3.frac (-103761462149) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-103761462149 : Int) * 1099511627776 = (-103761462149 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E2AtanValue.lo))) = q11EdgeS004G006082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082E2.g.hi = N3.frac (-103761462147) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-103761462147 : Int) * 1099511627776 = (-103761462147 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E2AtanValue.hi))) = q11EdgeS004G006082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082E2.l.lo = N3.frac (-943154740417) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-943154740417 : Int) * 2199023255552 = (-943154740417 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.lo) = q11EdgeS004G006082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082E2.l.hi = N3.frac (-943154740415) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-943154740415 : Int) * 2199023255552 = (-943154740415 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E2LogValue.hi) = q11EdgeS004G006082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082E2.a.lo = N3.frac (350075336053) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (350075336053 : Int) * 1099511627776 = (350075336053 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G006082E2AtanValue.lo = q11EdgeS004G006082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082E2.a.hi = N3.frac (350075336055) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (350075336055 : Int) * 1099511627776 = (350075336055 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G006082E2AtanValue.hi = q11EdgeS004G006082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082E2_exact : edge (q11EdgeS004G006082X - 2) q11EdgeS004G006082Y = q11EdgeS004G006082E2 := by
  rw [q11EdgeS004G006082E2U_exact]
  exact q11EdgeS004G006082E2AtU_exact

end Li2Lean.P0.Q11Data
end
