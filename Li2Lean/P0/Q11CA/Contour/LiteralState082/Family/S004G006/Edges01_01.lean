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
def q11EdgeS004G006082P01U : Rat := ((1241382792007733576143 : Rat) / 678774196481847722500)
def q11EdgeS004G006082P01LogArgument : Rat := ((1717279526149451946665549920711959578756449 : Rat) / 460734409809578017100914447678437006250000)
def q11EdgeS004G006082P01AtanArgument : Rat := ((1241382792007733576143 : Rat) / 419819353837500000000)
theorem q11EdgeS004G006082P01U_exact : q11EdgeS004G006082X - pinnedEdge 1 = q11EdgeS004G006082P01U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 32 - (12 : Int) * 1357548392963695445000) * (678774196481847722500 : Int) = (1241382792007733576143 : Int) * 1357548392963695445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G006082X - pinnedEdge 1) = N3.frac (1241382792007733576143) (678774196481847722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082P01U = N3.frac (1241382792007733576143) (678774196481847722500) := rfl
  have hInt9 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1241382792007733576143 : Int) * 678774196481847722500 = (1241382792007733576143 : Int) * 678774196481847722500 := rfl
  have hBridge12 : (q11EdgeS004G006082X - pinnedEdge 1) = q11EdgeS004G006082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082P01LogArgument_exact : q11EdgeS004G006082P01U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082P01LogArgument := by
  have hBridge1 : q11EdgeS004G006082P01U = N3.frac (1241382792007733576143) (678774196481847722500) := rfl
  have hInt2 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1241382792007733576143 : Int) * (1241382792007733576143 : Int) * (460734409809578017100914447678437006250000 : Int) = (1541031236292915920689143670711959578756449 : Int) * 678774196481847722500 * 678774196481847722500 := rfl
  have hBridge6 : (q11EdgeS004G006082P01U * q11EdgeS004G006082P01U) = N3.frac (1541031236292915920689143670711959578756449) (460734409809578017100914447678437006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01U ^ 2) = (q11EdgeS004G006082P01U * q11EdgeS004G006082P01U) := pow_two q11EdgeS004G006082P01U
  have hBridge8 : (q11EdgeS004G006082P01U ^ 2) = N3.frac (1541031236292915920689143670711959578756449) (460734409809578017100914447678437006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1541031236292915920689143670711959578756449 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 460734409809578017100914447678437006250000) * (460734409809578017100914447678437006250000 : Int) = (1717279526149451946665549920711959578756449 : Int) * 460734409809578017100914447678437006250000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082P01U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (1717279526149451946665549920711959578756449) (460734409809578017100914447678437006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082P01LogArgument = N3.frac (1717279526149451946665549920711959578756449) (460734409809578017100914447678437006250000) := rfl
  have hInt23 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1717279526149451946665549920711959578756449 : Int) * 460734409809578017100914447678437006250000 = (1717279526149451946665549920711959578756449 : Int) * 460734409809578017100914447678437006250000 := rfl
  have hBridge26 : ((q11EdgeS004G006082P01U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082P01AtanArgument_exact : q11EdgeS004G006082P01U / q11EdgeS004G006082Y = q11EdgeS004G006082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G006082P01U = N3.frac (1241382792007733576143) (678774196481847722500) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1241382792007733576143 : Int) * 271509678592739089 * (419819353837500000000 : Int) = (1241382792007733576143 : Int) * 678774196481847722500 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082P01U / q11EdgeS004G006082Y) = N3.frac (1241382792007733576143) (419819353837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082P01AtanArgument = N3.frac (1241382792007733576143) (419819353837500000000) := rfl
  have hInt10 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1241382792007733576143 : Int) * 419819353837500000000 = (1241382792007733576143 : Int) * 419819353837500000000 := rfl
  have hBridge13 : (q11EdgeS004G006082P01U / q11EdgeS004G006082Y) = q11EdgeS004G006082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082P01LogK : Int := 2
def q11EdgeS004G006082P01LogDown : Rat := ((1024542972557 : Rat) / 1099511627776)
def q11EdgeS004G006082P01LogUp : Rat := ((512271486279 : Rat) / 549755813888)
def q11EdgeS004G006082P01LogY : Rat := ((-74968655219 : Rat) / 2124054600333)
theorem q11EdgeS004G006082P01LogK_exact : logRed q11EdgeS004G006082P01LogArgument = q11EdgeS004G006082P01LogK := by
  have hBridge1 : q11EdgeS004G006082P01LogArgument = N3.frac (1717279526149451946665549920711959578756449) (460734409809578017100914447678437006250000) := rfl
  have hInt2 : (460734409809578017100914447678437006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-100902921735000914224441278504435525233951 : Int) * 1717279526149451946665549920711959578756449 + (376091991253255402376746994478500149574460 : Int) * 460734409809578017100914447678437006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082P01LogArgument.num = (1717279526149451946665549920711959578756449 : Int) ∧ q11EdgeS004G006082P01LogArgument.den = (460734409809578017100914447678437006250000 : Nat) := N3.canonical hInt2 (-100902921735000914224441278504435525233951) (376091991253255402376746994478500149574460) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1717279526149451946665549920711959578756449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1717279526149451946665549920711959578756449 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1717279526149451946665549920711959578756449 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 460734409809578017100914447678437006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (460734409809578017100914447678437006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 460734409809578017100914447678437006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1717279526149451946665549920711959578756449 : Int) * 1 * (1842937639238312068403657790713748025000000 : Int) = (1717279526149451946665549920711959578756449 : Int) * 460734409809578017100914447678437006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082P01LogArgument / pow2z (2 : Int)) = N3.frac (1717279526149451946665549920711959578756449) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1717279526149451946665549920711959578756449 : Int) * 3 ≤ (4 : Int) * 1842937639238312068403657790713748025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2219911978504892433617981400719113363730653 rfl
  have hBridge42 : (q11EdgeS004G006082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt45 : (2 : Int) * 1842937639238312068403657790713748025000000 ≤ (1717279526149451946665549920711959578756449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1465963299971731703189334180708382686269347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G006082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1717279526149451946665549920711959578756449 : Int) - (Nat.log2 460734409809578017100914447678437006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G006082P01LogDown_exact : rdn (q11EdgeS004G006082P01LogArgument / pow2z q11EdgeS004G006082P01LogK) = q11EdgeS004G006082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P01LogArgument = N3.frac (1717279526149451946665549920711959578756449) (460734409809578017100914447678437006250000) := rfl
  have hInt10 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1717279526149451946665549920711959578756449 : Int) * 1 * (1842937639238312068403657790713748025000000 : Int) = (1717279526149451946665549920711959578756449 : Int) * 460734409809578017100914447678437006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P01LogArgument / pow2z q11EdgeS004G006082P01LogK) = N3.frac (1717279526149451946665549920711959578756449) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1842937639238312068403657790713748025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1024542972557 : Int) * 1842937639238312068403657790713748025000000 ≤ (1717279526149451946665549920711959578756449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581539447040058114539621049030559922527424 rfl
  have hInt18 : (1717279526149451946665549920711959578756449 : Int) * 1099511627776 < ((1024542972557 : Int)+1) * 1842937639238312068403657790713748025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261398192198253953864036741683188102472575 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082P01LogArgument / pow2z q11EdgeS004G006082P01LogK)) = N3.frac (1024542972557) 1099511627776 := root129_rdn_cert (1024542972557 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P01LogDown = N3.frac (1024542972557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1024542972557 : Int) * 1099511627776 = (1024542972557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082P01LogArgument / pow2z q11EdgeS004G006082P01LogK)) = q11EdgeS004G006082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P01LogUp_exact : rup (q11EdgeS004G006082P01LogArgument / pow2z q11EdgeS004G006082P01LogK) = q11EdgeS004G006082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P01LogArgument = N3.frac (1717279526149451946665549920711959578756449) (460734409809578017100914447678437006250000) := rfl
  have hInt10 : (460734409809578017100914447678437006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1717279526149451946665549920711959578756449 : Int) * 1 * (1842937639238312068403657790713748025000000 : Int) = (1717279526149451946665549920711959578756449 : Int) * 460734409809578017100914447678437006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P01LogArgument / pow2z q11EdgeS004G006082P01LogK) = N3.frac (1717279526149451946665549920711959578756449) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1842937639238312068403657790713748025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1024542972558 : Int)-1) * 1842937639238312068403657790713748025000000 < (1717279526149451946665549920711959578756449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581539447040058114539621049030559922527423 rfl
  have hInt18 : (1717279526149451946665549920711959578756449 : Int) * 1099511627776 ≤ (1024542972558 : Int) * 1842937639238312068403657790713748025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1261398192198253953864036741683188102472576 rfl
  have hBridge19 : (rup (q11EdgeS004G006082P01LogArgument / pow2z q11EdgeS004G006082P01LogK)) = N3.frac (1024542972558) 1099511627776 := root129_rup_cert (1024542972558 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P01LogUp = N3.frac (512271486279) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1024542972558 : Int) * 549755813888 = (512271486279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082P01LogArgument / pow2z q11EdgeS004G006082P01LogK)) = q11EdgeS004G006082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P01LogY_exact : logCoordinate q11EdgeS004G006082P01LogDown = q11EdgeS004G006082P01LogY := by
  have hBridge1 : q11EdgeS004G006082P01LogDown = N3.frac (1024542972557) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1024542972557 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-74968655219 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082P01LogDown - (1 : Rat)) = N3.frac (-74968655219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1024542972557 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2124054600333 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082P01LogDown + (1 : Rat)) = N3.frac (2124054600333) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-74968655219 : Int) * 1099511627776 * (2124054600333 : Int) = (-74968655219 : Int) * 1099511627776 * (2124054600333 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082P01LogDown - (1 : Rat)) / (q11EdgeS004G006082P01LogDown + (1 : Rat))) = N3.frac (-74968655219) (2124054600333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082P01LogDown = ((q11EdgeS004G006082P01LogDown - (1 : Rat)) / (q11EdgeS004G006082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082P01LogDown = N3.frac (-74968655219) (2124054600333) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt23 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-74968655219 : Int) * 2124054600333 = (-74968655219 : Int) * 2124054600333 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082P01LogDown = q11EdgeS004G006082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082P01LogH0 : Rat := ((79993632985342244676844170089573786372791065382166846527276582112559691950771247985707060872449936208533127486015683618163212 : Rat) / 79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985)
def q11EdgeS004G006082P01LogH1 : Rat := ((5912173296429715570547554391127153724508551424986660307466651237376237261536338259879780005351975507 : Rat) / 17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865)
def q11EdgeS004G006082P01LogH2 : Rat := ((786373588803897741525672220277653084118403178384234205036519672715788596832 : Rat) / 3928369029372680724664826935096358850481828639838682908424374262696311140785)
def q11EdgeS004G006082P01LogH3 : Rat := ((24901981062697159709561404710334260257244592009135 : Rat) / 174144964593203805173831002945150589405412204679413)
def q11EdgeS004G006082P01LogH4 : Rat := ((613311976426440637830388 : Rat) / 5514187488572620444535531)
def q11EdgeS004G006082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P01LogP1 : Rat := ((5620299265345295937961 : Rat) / 4511607945195780363710889)
def q11EdgeS004G006082P01LogP2 : Rat := ((31587763832040873237778617082102366760837521 : Rat) / 20354606251153691513824402941640977982450777170321)
def q11EdgeS004G006082P01LogP3 : Rat := ((177532685859120029848720436808784647126129543737223486175617034681 : Rat) / 91832003284036692264892058223031765335938851320904275781349008738355325369)
def q11EdgeS004G006082P01LogP4 : Rat := ((997786823908789512588001943999587537949829161294975816369895637907991810223105361425441 : Rat) / 414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041)
def q11EdgeS004G006082P01LogP5 : Rat := ((5607860553385785861884768188740647147650813416815231972145558053771247321038061008765858879048390558063065801 : Rat) / 1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449)
def q11EdgeS004G006082P01LogP6 : Rat := ((31517854548352997010734191609339034270596469959393013770317999175879168090360153841642660979211942437589562613860778802147556771761 : Rat) / 8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161)
theorem q11EdgeS004G006082P01LogH6_exact : hsum (q11EdgeS004G006082P01LogY ^ 2) 6 0 = q11EdgeS004G006082P01LogH6 := by
  have hBridge1 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt2 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge6 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge8 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082P01LogH5_exact : hsum (q11EdgeS004G006082P01LogY ^ 2) 5 1 = q11EdgeS004G006082P01LogH5 := by
  have hBridge1 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt2 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge6 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge8 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5620299265345295937961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4511607945195780363710889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH6)) = q11EdgeS004G006082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 5 0 q11EdgeS004G006082P01LogH6 q11EdgeS004G006082P01LogH5 q11EdgeS004G006082P01LogH6_exact hBridge32
theorem q11EdgeS004G006082P01LogH4_exact : hsum (q11EdgeS004G006082P01LogY ^ 2) 4 2 = q11EdgeS004G006082P01LogH4 := by
  have hBridge1 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt2 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge6 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge8 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P01LogH4 = N3.frac (613311976426440637830388) (5514187488572620444535531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49627687397153584000819779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5620299265345295937961 : Int) * (1 : Int) * (49627687397153584000819779 : Int) = (5620299265345295937961 : Int) * 4511607945195780363710889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH5) = N3.frac (5620299265345295937961) (49627687397153584000819779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49627687397153584000819779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5514187488572620444535531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49627687397153584000819779 + (5620299265345295937961 : Int) * 9) * (5514187488572620444535531 : Int) = (613311976426440637830388 : Int) * 9 * 49627687397153584000819779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH5)) = N3.frac (613311976426440637830388) (5514187488572620444535531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5514187488572620444535531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5514187488572620444535531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (613311976426440637830388 : Int) * 5514187488572620444535531 = (613311976426440637830388 : Int) * 5514187488572620444535531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH5)) = q11EdgeS004G006082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 4 1 q11EdgeS004G006082P01LogH5 q11EdgeS004G006082P01LogH4 q11EdgeS004G006082P01LogH5_exact hBridge32
theorem q11EdgeS004G006082P01LogH3_exact : hsum (q11EdgeS004G006082P01LogY ^ 2) 3 3 = q11EdgeS004G006082P01LogH3 := by
  have hBridge1 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt2 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge6 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge8 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P01LogH3 = N3.frac (24901981062697159709561404710334260257244592009135) (174144964593203805173831002945150589405412204679413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P01LogH4 = N3.frac (613311976426440637830388) (5514187488572620444535531) := rfl
  have hInt19 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5514187488572620444535531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24877852084743400739118714706450084200773172097059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5620299265345295937961 : Int) * (613311976426440637830388 : Int) * (24877852084743400739118714706450084200773172097059 : Int) = (3446996850536995777527143412025150924488558868 : Int) * 4511607945195780363710889 * 5514187488572620444535531 := rfl
  have hBridge23 : ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH4) = N3.frac (3446996850536995777527143412025150924488558868) (24877852084743400739118714706450084200773172097059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24877852084743400739118714706450084200773172097059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174144964593203805173831002945150589405412204679413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24877852084743400739118714706450084200773172097059 + (3446996850536995777527143412025150924488558868 : Int) * 7) * (174144964593203805173831002945150589405412204679413 : Int) = (24901981062697159709561404710334260257244592009135 : Int) * 7 * 24877852084743400739118714706450084200773172097059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH4)) = N3.frac (24901981062697159709561404710334260257244592009135) (174144964593203805173831002945150589405412204679413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174144964593203805173831002945150589405412204679413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174144964593203805173831002945150589405412204679413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24901981062697159709561404710334260257244592009135 : Int) * 174144964593203805173831002945150589405412204679413 = (24901981062697159709561404710334260257244592009135 : Int) * 174144964593203805173831002945150589405412204679413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH4)) = q11EdgeS004G006082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 3 2 q11EdgeS004G006082P01LogH4 q11EdgeS004G006082P01LogH3 q11EdgeS004G006082P01LogH4_exact hBridge32
theorem q11EdgeS004G006082P01LogH2_exact : hsum (q11EdgeS004G006082P01LogY ^ 2) 2 4 = q11EdgeS004G006082P01LogH2 := by
  have hBridge1 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt2 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge6 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge8 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P01LogH2 = N3.frac (786373588803897741525672220277653084118403178384234205036519672715788596832) (3928369029372680724664826935096358850481828639838682908424374262696311140785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P01LogH3 = N3.frac (24901981062697159709561404710334260257244592009135) (174144964593203805173831002945150589405412204679413) := rfl
  have hInt19 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174144964593203805173831002945150589405412204679413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (785673805874536144932965387019271770096365727967736581684874852539262228157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5620299265345295937961 : Int) * (24901981062697159709561404710334260257244592009135 : Int) * (785673805874536144932965387019271770096365727967736581684874852539262228157 : Int) = (139956585872319318541366651676262804407490083299524670328964035305273735 : Int) * 4511607945195780363710889 * 174144964593203805173831002945150589405412204679413 := rfl
  have hBridge23 : ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH3) = N3.frac (139956585872319318541366651676262804407490083299524670328964035305273735) (785673805874536144932965387019271770096365727967736581684874852539262228157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (785673805874536144932965387019271770096365727967736581684874852539262228157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3928369029372680724664826935096358850481828639838682908424374262696311140785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 785673805874536144932965387019271770096365727967736581684874852539262228157 + (139956585872319318541366651676262804407490083299524670328964035305273735 : Int) * 5) * (3928369029372680724664826935096358850481828639838682908424374262696311140785 : Int) = (786373588803897741525672220277653084118403178384234205036519672715788596832 : Int) * 5 * 785673805874536144932965387019271770096365727967736581684874852539262228157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH3)) = N3.frac (786373588803897741525672220277653084118403178384234205036519672715788596832) (3928369029372680724664826935096358850481828639838682908424374262696311140785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3928369029372680724664826935096358850481828639838682908424374262696311140785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3928369029372680724664826935096358850481828639838682908424374262696311140785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (786373588803897741525672220277653084118403178384234205036519672715788596832 : Int) * 3928369029372680724664826935096358850481828639838682908424374262696311140785 = (786373588803897741525672220277653084118403178384234205036519672715788596832 : Int) * 3928369029372680724664826935096358850481828639838682908424374262696311140785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH3)) = q11EdgeS004G006082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 2 3 q11EdgeS004G006082P01LogH3 q11EdgeS004G006082P01LogH2 q11EdgeS004G006082P01LogH3_exact hBridge32
theorem q11EdgeS004G006082P01LogH1_exact : hsum (q11EdgeS004G006082P01LogY ^ 2) 1 5 = q11EdgeS004G006082P01LogH1 := by
  have hBridge1 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt2 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge6 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge8 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P01LogH1 = N3.frac (5912173296429715570547554391127153724508551424986660307466651237376237261536338259879780005351975507) (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P01LogH2 = N3.frac (786373588803897741525672220277653084118403178384234205036519672715788596832) (3928369029372680724664826935096358850481828639838682908424374262696311140785) := rfl
  have hInt19 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3928369029372680724664826935096358850481828639838682908424374262696311140785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5620299265345295937961 : Int) * (786373588803897741525672220277653084118403178384234205036519672715788596832 : Int) * (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 : Int) = (4419654903441490311765695157010248253057458181975003848416358565005371455319697892196893513139552 : Int) * 4511607945195780363710889 * 3928369029372680724664826935096358850481828639838682908424374262696311140785 := rfl
  have hBridge23 : ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH2) = N3.frac (4419654903441490311765695157010248253057458181975003848416358565005371455319697892196893513139552) (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 + (4419654903441490311765695157010248253057458181975003848416358565005371455319697892196893513139552 : Int) * 3) * (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 : Int) = (5912173296429715570547554391127153724508551424986660307466651237376237261536338259879780005351975507 : Int) * 3 * 17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH2)) = N3.frac (5912173296429715570547554391127153724508551424986660307466651237376237261536338259879780005351975507) (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5912173296429715570547554391127153724508551424986660307466651237376237261536338259879780005351975507 : Int) * 17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 = (5912173296429715570547554391127153724508551424986660307466651237376237261536338259879780005351975507 : Int) * 17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH2)) = q11EdgeS004G006082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 1 4 q11EdgeS004G006082P01LogH2 q11EdgeS004G006082P01LogH1 q11EdgeS004G006082P01LogH2_exact hBridge32
theorem q11EdgeS004G006082P01LogH0_exact : hsum (q11EdgeS004G006082P01LogY ^ 2) 0 6 = q11EdgeS004G006082P01LogH0 := by
  have hBridge1 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt2 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge6 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge8 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P01LogH0 = N3.frac (79993632985342244676844170089573786372791065382166846527276582112559691950771247985707060872449936208533127486015683618163212) (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P01LogH1 = N3.frac (5912173296429715570547554391127153724508551424986660307466651237376237261536338259879780005351975507) (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865) := rfl
  have hInt19 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5620299265345295937961 : Int) * (5912173296429715570547554391127153724508551424986660307466651237376237261536338259879780005351975507 : Int) * (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 : Int) = (33228183234518006969086151522444128659236338861387644418915665964216592800215783798668774539771963220336446337633863521227 : Int) * 4511607945195780363710889 * 17723260924578822240707366087910430428766481900414055910854704636433695670243055685962749335516507865 := rfl
  have hBridge23 : ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH1) = N3.frac (33228183234518006969086151522444128659236338861387644418915665964216592800215783798668774539771963220336446337633863521227) (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 + (33228183234518006969086151522444128659236338861387644418915665964216592800215783798668774539771963220336446337633863521227 : Int) * 1) * (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 : Int) = (79993632985342244676844170089573786372791065382166846527276582112559691950771247985707060872449936208533127486015683618163212 : Int) * 1 * 79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH1)) = N3.frac (79993632985342244676844170089573786372791065382166846527276582112559691950771247985707060872449936208533127486015683618163212) (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79993632985342244676844170089573786372791065382166846527276582112559691950771247985707060872449936208533127486015683618163212 : Int) * 79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 = (79993632985342244676844170089573786372791065382166846527276582112559691950771247985707060872449936208533127486015683618163212 : Int) * 79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P01LogY ^ 2) * q11EdgeS004G006082P01LogH1)) = q11EdgeS004G006082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 0 5 q11EdgeS004G006082P01LogH1 q11EdgeS004G006082P01LogH0 q11EdgeS004G006082P01LogH1_exact hBridge32
theorem q11EdgeS004G006082P01LogP0_exact : (q11EdgeS004G006082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P01LogP0 := by
  have hBridge1 : q11EdgeS004G006082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082P01LogP1_exact : (q11EdgeS004G006082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P01LogP1 := by
  have hBridge1 : q11EdgeS004G006082P01LogP1 = N3.frac (5620299265345295937961) (4511607945195780363710889) := rfl
  have hBridge2 : q11EdgeS004G006082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt4 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge8 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge10 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5620299265345295937961 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 1 * 4511607945195780363710889 := rfl
  have hBridge15 : (q11EdgeS004G006082P01LogP0 * (q11EdgeS004G006082P01LogY ^ 2)) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5620299265345295937961 : Int) * 4511607945195780363710889 = (5620299265345295937961 : Int) * 4511607945195780363710889 := rfl
  have hBridge19 : (q11EdgeS004G006082P01LogP0 * (q11EdgeS004G006082P01LogY ^ 2)) = q11EdgeS004G006082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 0 q11EdgeS004G006082P01LogP0 q11EdgeS004G006082P01LogP1 q11EdgeS004G006082P01LogP0_exact hBridge19
theorem q11EdgeS004G006082P01LogP2_exact : (q11EdgeS004G006082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P01LogP2 := by
  have hBridge1 : q11EdgeS004G006082P01LogP2 = N3.frac (31587763832040873237778617082102366760837521) (20354606251153691513824402941640977982450777170321) := rfl
  have hBridge2 : q11EdgeS004G006082P01LogP1 = N3.frac (5620299265345295937961) (4511607945195780363710889) := rfl
  have hBridge3 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt4 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge8 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge10 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge9.trans hBridge8
  have hInt11 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20354606251153691513824402941640977982450777170321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5620299265345295937961 : Int) * (5620299265345295937961 : Int) * (20354606251153691513824402941640977982450777170321 : Int) = (31587763832040873237778617082102366760837521 : Int) * 4511607945195780363710889 * 4511607945195780363710889 := rfl
  have hBridge15 : (q11EdgeS004G006082P01LogP1 * (q11EdgeS004G006082P01LogY ^ 2)) = N3.frac (31587763832040873237778617082102366760837521) (20354606251153691513824402941640977982450777170321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20354606251153691513824402941640977982450777170321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20354606251153691513824402941640977982450777170321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31587763832040873237778617082102366760837521 : Int) * 20354606251153691513824402941640977982450777170321 = (31587763832040873237778617082102366760837521 : Int) * 20354606251153691513824402941640977982450777170321 := rfl
  have hBridge19 : (q11EdgeS004G006082P01LogP1 * (q11EdgeS004G006082P01LogY ^ 2)) = q11EdgeS004G006082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 1 q11EdgeS004G006082P01LogP1 q11EdgeS004G006082P01LogP2 q11EdgeS004G006082P01LogP1_exact hBridge19
theorem q11EdgeS004G006082P01LogP3_exact : (q11EdgeS004G006082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P01LogP3 := by
  have hBridge1 : q11EdgeS004G006082P01LogP3 = N3.frac (177532685859120029848720436808784647126129543737223486175617034681) (91832003284036692264892058223031765335938851320904275781349008738355325369) := rfl
  have hBridge2 : q11EdgeS004G006082P01LogP2 = N3.frac (31587763832040873237778617082102366760837521) (20354606251153691513824402941640977982450777170321) := rfl
  have hBridge3 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt4 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge8 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge10 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge9.trans hBridge8
  have hInt11 : (20354606251153691513824402941640977982450777170321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (91832003284036692264892058223031765335938851320904275781349008738355325369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31587763832040873237778617082102366760837521 : Int) * (5620299265345295937961 : Int) * (91832003284036692264892058223031765335938851320904275781349008738355325369 : Int) = (177532685859120029848720436808784647126129543737223486175617034681 : Int) * 20354606251153691513824402941640977982450777170321 * 4511607945195780363710889 := rfl
  have hBridge15 : (q11EdgeS004G006082P01LogP2 * (q11EdgeS004G006082P01LogY ^ 2)) = N3.frac (177532685859120029848720436808784647126129543737223486175617034681) (91832003284036692264892058223031765335938851320904275781349008738355325369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91832003284036692264892058223031765335938851320904275781349008738355325369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (91832003284036692264892058223031765335938851320904275781349008738355325369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177532685859120029848720436808784647126129543737223486175617034681 : Int) * 91832003284036692264892058223031765335938851320904275781349008738355325369 = (177532685859120029848720436808784647126129543737223486175617034681 : Int) * 91832003284036692264892058223031765335938851320904275781349008738355325369 := rfl
  have hBridge19 : (q11EdgeS004G006082P01LogP2 * (q11EdgeS004G006082P01LogY ^ 2)) = q11EdgeS004G006082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 2 q11EdgeS004G006082P01LogP2 q11EdgeS004G006082P01LogP3 q11EdgeS004G006082P01LogP2_exact hBridge19
theorem q11EdgeS004G006082P01LogP4_exact : (q11EdgeS004G006082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P01LogP4 := by
  have hBridge1 : q11EdgeS004G006082P01LogP4 = N3.frac (997786823908789512588001943999587537949829161294975816369895637907991810223105361425441) (414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041) := rfl
  have hBridge2 : q11EdgeS004G006082P01LogP3 = N3.frac (177532685859120029848720436808784647126129543737223486175617034681) (91832003284036692264892058223031765335938851320904275781349008738355325369) := rfl
  have hBridge3 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt4 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge8 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge10 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge9.trans hBridge8
  have hInt11 : (91832003284036692264892058223031765335938851320904275781349008738355325369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177532685859120029848720436808784647126129543737223486175617034681 : Int) * (5620299265345295937961 : Int) * (414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041 : Int) = (997786823908789512588001943999587537949829161294975816369895637907991810223105361425441 : Int) * 91832003284036692264892058223031765335938851320904275781349008738355325369 * 4511607945195780363710889 := rfl
  have hBridge15 : (q11EdgeS004G006082P01LogP3 * (q11EdgeS004G006082P01LogY ^ 2)) = N3.frac (997786823908789512588001943999587537949829161294975816369895637907991810223105361425441) (414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (997786823908789512588001943999587537949829161294975816369895637907991810223105361425441 : Int) * 414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041 = (997786823908789512588001943999587537949829161294975816369895637907991810223105361425441 : Int) * 414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041 := rfl
  have hBridge19 : (q11EdgeS004G006082P01LogP3 * (q11EdgeS004G006082P01LogY ^ 2)) = q11EdgeS004G006082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 3 q11EdgeS004G006082P01LogP3 q11EdgeS004G006082P01LogP4 q11EdgeS004G006082P01LogP3_exact hBridge19
theorem q11EdgeS004G006082P01LogP5_exact : (q11EdgeS004G006082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P01LogP5 := by
  have hBridge1 : q11EdgeS004G006082P01LogP5 = N3.frac (5607860553385785861884768188740647147650813416815231972145558053771247321038061008765858879048390558063065801) (1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449) := rfl
  have hBridge2 : q11EdgeS004G006082P01LogP4 = N3.frac (997786823908789512588001943999587537949829161294975816369895637907991810223105361425441) (414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041) := rfl
  have hBridge3 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt4 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge8 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge10 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge9.trans hBridge8
  have hInt11 : (414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (997786823908789512588001943999587537949829161294975816369895637907991810223105361425441 : Int) * (5620299265345295937961 : Int) * (1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449 : Int) = (5607860553385785861884768188740647147650813416815231972145558053771247321038061008765858879048390558063065801 : Int) * 414309995639504935497055311145958113919216460009679229084915173319229249434253249801726607843243041 * 4511607945195780363710889 := rfl
  have hBridge15 : (q11EdgeS004G006082P01LogP4 * (q11EdgeS004G006082P01LogY ^ 2)) = N3.frac (5607860553385785861884768188740647147650813416815231972145558053771247321038061008765858879048390558063065801) (1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5607860553385785861884768188740647147650813416815231972145558053771247321038061008765858879048390558063065801 : Int) * 1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449 = (5607860553385785861884768188740647147650813416815231972145558053771247321038061008765858879048390558063065801 : Int) * 1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449 := rfl
  have hBridge19 : (q11EdgeS004G006082P01LogP4 * (q11EdgeS004G006082P01LogY ^ 2)) = q11EdgeS004G006082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 4 q11EdgeS004G006082P01LogP4 q11EdgeS004G006082P01LogP5 q11EdgeS004G006082P01LogP4_exact hBridge19
theorem q11EdgeS004G006082P01LogP6_exact : (q11EdgeS004G006082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P01LogP6 := by
  have hBridge1 : q11EdgeS004G006082P01LogP6 = N3.frac (31517854548352997010734191609339034270596469959393013770317999175879168090360153841642660979211942437589562613860778802147556771761) (8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161) := rfl
  have hBridge2 : q11EdgeS004G006082P01LogP5 = N3.frac (5607860553385785861884768188740647147650813416815231972145558053771247321038061008765858879048390558063065801) (1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449) := rfl
  have hBridge3 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hInt4 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge8 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge10 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge9.trans hBridge8
  have hInt11 : (1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5607860553385785861884768188740647147650813416815231972145558053771247321038061008765858879048390558063065801 : Int) * (5620299265345295937961 : Int) * (8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161 : Int) = (31517854548352997010734191609339034270596469959393013770317999175879168090360153841642660979211942437589562613860778802147556771761 : Int) * 1869204268101219584490586377772628779732951847765582155703166228621712410965556596927728646444653190150169141187279085173449 * 4511607945195780363710889 := rfl
  have hBridge15 : (q11EdgeS004G006082P01LogP5 * (q11EdgeS004G006082P01LogY ^ 2)) = N3.frac (31517854548352997010734191609339034270596469959393013770317999175879168090360153841642660979211942437589562613860778802147556771761) (8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31517854548352997010734191609339034270596469959393013770317999175879168090360153841642660979211942437589562613860778802147556771761 : Int) * 8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161 = (31517854548352997010734191609339034270596469959393013770317999175879168090360153841642660979211942437589562613860778802147556771761 : Int) * 8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161 := rfl
  have hBridge19 : (q11EdgeS004G006082P01LogP5 * (q11EdgeS004G006082P01LogY ^ 2)) = q11EdgeS004G006082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01LogY ^ 2) 5 q11EdgeS004G006082P01LogP5 q11EdgeS004G006082P01LogP6 q11EdgeS004G006082P01LogP5_exact hBridge19
def q11EdgeS004G006082P01LogPositive : QI := ⟨((1446599837041 : Rat) / 1099511627776), ((1446599837043 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082P01LogPositive_exact : logPos q11EdgeS004G006082P01LogArgument q11EdgeS004G006082P01LogK = q11EdgeS004G006082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082P01LogArgument q11EdgeS004G006082P01LogK q11EdgeS004G006082P01LogDown q11EdgeS004G006082P01LogUp q11EdgeS004G006082P01LogY q11EdgeS004G006082P01LogH0 q11EdgeS004G006082P01LogP6 q11EdgeS004G006082P01LogPositive
    q11EdgeS004G006082P01LogDown_exact q11EdgeS004G006082P01LogUp_exact q11EdgeS004G006082P01LogY_exact q11EdgeS004G006082P01LogH0_exact q11EdgeS004G006082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P01LogDown = N3.frac (1024542972557) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P01LogUp = N3.frac (512271486279) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G006082P01LogY = N3.frac (-74968655219) (2124054600333) := rfl
  have hBridge7 : q11EdgeS004G006082P01LogH0 = N3.frac (79993632985342244676844170089573786372791065382166846527276582112559691950771247985707060872449936208533127486015683618163212) (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985) := rfl
  have hBridge8 : q11EdgeS004G006082P01LogP6 = N3.frac (31517854548352997010734191609339034270596469959393013770317999175879168090360153841642660979211942437589562613860778802147556771761) (8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1024542972557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024542972556 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2124054600333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2124054600332 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-74968655219 : Int) * 1 < (0 : Int) * 2124054600333 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74968655218 rfl
  have hBridge16 : q11EdgeS004G006082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G006082P01LogY) = N3.frac (74968655219) (2124054600333) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-74968655219) (2124054600333))
  have hInt18 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-74968655219 : Int) * (79993632985342244676844170089573786372791065382166846527276582112559691950771247985707060872449936208533127486015683618163212 : Int) * (169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005 : Int) = (-5997015090993348421893868660435449537242133983359352788435885563449230195414219211378820886480544603456064120238882029196664286497603428 : Int) * 2124054600333 * 79960404802107726669875083938051342244131829043305458882857666446595475357971032201908392097910164245312791039678049754641985 := rfl
  have hBridge22 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0) = N3.frac (-5997015090993348421893868660435449537242133983359352788435885563449230195414219211378820886480544603456064120238882029196664286497603428) (169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5997015090993348421893868660435449537242133983359352788435885563449230195414219211378820886480544603456064120238882029196664286497603428 : Int) * (169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005 : Int) = (-11994030181986696843787737320870899074484267966718705576871771126898460390828438422757641772961089206912128240477764058393328572995206856 : Int) * 1 * 169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0)) = N3.frac (-11994030181986696843787737320870899074484267966718705576871771126898460390828438422757641772961089206912128240477764058393328572995206856) (169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17912400591873398872003281781704298293321233858612862172794940091701392052102126769407603613947661415564028852285845881241101864646314811393685004673906100991613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74968655219 : Int) * (31517854548352997010734191609339034270596469959393013770317999175879168090360153841642660979211942437589562613860778802147556771761 : Int) * (17912400591873398872003281781704298293321233858612862172794940091701392052102126769407603613947661415564028852285845881241101864646314811393685004673906100991613 : Int) = (2362851170878066797203069252815220800710771905864225779864289336206411493770757010889906975552245038930926345031541156485024000385379084470659 : Int) * 2124054600333 * 8433116827159325833036131123608247466500949388150401607633276638161519450391878246645405517266242298250887791193456254266571552339354404761854986161 := rfl
  have hBridge32 : ((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) = N3.frac (2362851170878066797203069252815220800710771905864225779864289336206411493770757010889906975552245038930926345031541156485024000385379084470659) (17912400591873398872003281781704298293321233858612862172794940091701392052102126769407603613947661415564028852285845881241101864646314811393685004673906100991613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2124054600333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-74968655219 : Int) * (-74968655219 : Int) * (4511607945195780363710889 : Int) = (5620299265345295937961 : Int) * 2124054600333 * 2124054600333 := rfl
  have hBridge37 : (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) = N3.frac (5620299265345295937961) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G006082P01LogY ^ 2) = (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogY) := pow_two q11EdgeS004G006082P01LogY
  have hBridge39 : (q11EdgeS004G006082P01LogY ^ 2) = N3.frac (5620299265345295937961) (4511607945195780363710889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4511607945195780363710889 - (5620299265345295937961 : Int) * 1) * (4511607945195780363710889 : Int) = (4505987645930435067772928 : Int) * 1 * 4511607945195780363710889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2)) = N3.frac (4505987645930435067772928) (4511607945195780363710889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17912400591873398872003281781704298293321233858612862172794940091701392052102126769407603613947661415564028852285845881241101864646314811393685004673906100991613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4511607945195780363710889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (17890086363086236821735858246797938706878952878490032381729488109141126452959881554325814749607604125147488736393970677243883181910225372462674229292851345227776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4505987645930435067772928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2362851170878066797203069252815220800710771905864225779864289336206411493770757010889906975552245038930926345031541156485024000385379084470659 : Int) * 4511607945195780363710889 * (17890086363086236821735858246797938706878952878490032381729488109141126452959881554325814749607604125147488736393970677243883181910225372462674229292851345227776 : Int) = (2362851170878066797203069252815220800710771905864225779864289336206411493770757010889906975552245038930926345031541156485024000385379084470659 : Int) * 17912400591873398872003281781704298293321233858612862172794940091701392052102126769407603613947661415564028852285845881241101864646314811393685004673906100991613 * (4505987645930435067772928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2))) = N3.frac (2362851170878066797203069252815220800710771905864225779864289336206411493770757010889906975552245038930926345031541156485024000385379084470659) (17890086363086236821735858246797938706878952878490032381729488109141126452959881554325814749607604125147488736393970677243883181910225372462674229292851345227776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17890086363086236821735858246797938706878952878490032381729488109141126452959881554325814749607604125147488736393970677243883181910225372462674229292851345227776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8945043181543118410867929123398969353439476439245016190864744054570563226479940777162907374803802062573744368196985338621941590955112686231337114646425672613888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2362851170878066797203069252815220800710771905864225779864289336206411493770757010889906975552245038930926345031541156485024000385379084470659 : Int) * (8945043181543118410867929123398969353439476439245016190864744054570563226479940777162907374803802062573744368196985338621941590955112686231337114646425672613888 : Int) = (2362851170878066797203069252815220800710771905864225779864289336206411493770757010889906975552245038930926345031541156485024000385379084470659 : Int) * 1 * 17890086363086236821735858246797938706878952878490032381729488109141126452959881554325814749607604125147488736393970677243883181910225372462674229292851345227776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2)))) = N3.frac (2362851170878066797203069252815220800710771905864225779864289336206411493770757010889906975552245038930926345031541156485024000385379084470659) (8945043181543118410867929123398969353439476439245016190864744054570563226479940777162907374803802062573744368196985338621941590955112686231337114646425672613888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G006082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G006082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G006082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G006082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((512271486279 : Int) * 1099511627776 - (1024542972557 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G006082P01LogUp - q11EdgeS004G006082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1024542972557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1024542972557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1024542972557 : Int) = (1 : Int) * 1099511627776 * (1024542972557 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G006082P01LogUp - q11EdgeS004G006082P01LogDown) / q11EdgeS004G006082P01LogDown) = N3.frac (1) (1024542972557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8945043181543118410867929123398969353439476439245016190864744054570563226479940777162907374803802062573744368196985338621941590955112686231337114646425672613888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11994030181986696843787737320870899074484267966718705576871771126898460390828438422757641772961089206912128240477764058393328572995206856 : Int) * 8945043181543118410867929123398969353439476439245016190864744054570563226479940777162907374803802062573744368196985338621941590955112686231337114646425672613888 - (2362851170878066797203069252815220800710771905864225779864289336206411493770757010889906975552245038930926345031541156485024000385379084470659 : Int) * 169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005) * (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 : Int) = (-243202283212269708089416890996203495203679246953915417224205596660026399428859565896408966734642540841569436264861004312738570655200053670654481258912611206778371 : Int) * 169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005 * 8945043181543118410867929123398969353439476439245016190864744054570563226479940777162907374803802062573744368196985338621941590955112686231337114646425672613888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2))))) = N3.frac (-243202283212269708089416890996203495203679246953915417224205596660026399428859565896408966734642540841569436264861004312738570655200053670654481258912611206778371) (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G006082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-243202283212269708089416890996203495203679246953915417224205596660026399428859565896408966734642540841569436264861004312738570655200053670654481258912611206778371 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880) * (328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000 : Int) = (432107538410986276917638689341599344586052637886156817193105520919944162843532510679581497400533349354620076685291682914477374290649848738000083529408144476508425790534135025517 : Int) * 3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2))))) + ((q11EdgeS004G006082P01LogK : Rat) * L2.lo)) = N3.frac (432107538410986276917638689341599344586052637886156817193105520919944162843532510679581497400533349354620076685291682914477374290649848738000083529408144476508425790534135025517) (328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8945043181543118410867929123398969353439476439245016190864744054570563226479940777162907374803802062573744368196985338621941590955112686231337114646425672613888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11994030181986696843787737320870899074484267966718705576871771126898460390828438422757641772961089206912128240477764058393328572995206856 : Int) * 8945043181543118410867929123398969353439476439245016190864744054570563226479940777162907374803802062573744368196985338621941590955112686231337114646425672613888 + (2362851170878066797203069252815220800710771905864225779864289336206411493770757010889906975552245038930926345031541156485024000385379084470659 : Int) * 169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005) * (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 : Int) = (-243202283212269706270021489420092061357315922286195400676911229144572548933356777017472116531159642456341065089632324335925284980913363177186000962170716164370941 : Int) * 169840265664405821327792726445072471481193631453142458216665405369148376700001310909416002737405229320616246940356103516588970160676781005 * 8945043181543118410867929123398969353439476439245016190864744054570563226479940777162907374803802062573744368196985338621941590955112686231337114646425672613888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2))))) = N3.frac (-243202283212269706270021489420092061357315922286195400676911229144572548933356777017472116531159642456341065089632324335925284980913363177186000962170716164370941) (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1024542972557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-243202283212269706270021489420092061357315922286195400676911229144572548933356777017472116531159642456341065089632324335925284980913363177186000962170716164370941 : Int) * 1024542972557 + (1 : Int) * 3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880) * (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 : Int) = (-243202283208908362024695065138556572587506337416689058822082421807496519706289551024418960024731417047344806569321108355086472439586176241977123006695638474863101 : Int) * 3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 * 1024542972557 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2))))) + ((q11EdgeS004G006082P01LogUp - q11EdgeS004G006082P01LogDown) / q11EdgeS004G006082P01LogDown)) = N3.frac (-243202283208908362024695065138556572587506337416689058822082421807496519706289551024418960024731417047344806569321108355086472439586176241977123006695638474863101) (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G006082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-243202283208908362024695065138556572587506337416689058822082421807496519706289551024418960024731417047344806569321108355086472439586176241977123006695638474863101 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880) * (328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000 : Int) = (432107538411306839859343392587471377113264896698321463799958202243067002026341946313623220689479565765508755080957693155588546144585620311964798845918574764853133239329238839443 : Int) * 3443841624894100588184152712508603201074198429109331233482926461009666842194777199207719339299463794090891581755839355369447512517718384199064789138873883956346880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2))))) + ((q11EdgeS004G006082P01LogUp - q11EdgeS004G006082P01LogDown) / q11EdgeS004G006082P01LogDown)) + ((q11EdgeS004G006082P01LogK : Rat) * L2.hi)) = N3.frac (432107538411306839859343392587471377113264896698321463799958202243067002026341946313623220689479565765508755080957693155588546144585620311964798845918574764853133239329238839443) (328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1446599837041 : Int) * 328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000 ≤ (432107538410986276917638689341599344586052637886156817193105520919944162843532510679581497400533349354620076685291682914477374290649848738000083529408144476508425790534135025517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69966815766899841225409044907014456346166823650625467213908973972984581498630793762097377867887413563702485128396224894519550646656712602648174594795589321486414398371965960192 rfl
  have hInt115 : (432107538410986276917638689341599344586052637886156817193105520919944162843532510679581497400533349354620076685291682914477374290649848738000083529408144476508425790534135025517 : Int) * 1099511627776 < ((1446599837041 : Int)+1) * 328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258463514976327219873085743502085427789479846605925439299584226425428775491685330124747194132564989894977818612662063238095301545050744386550966825461395766513585601628034039807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2))))) + ((q11EdgeS004G006082P01LogK : Rat) * L2.lo))) = N3.frac (1446599837041) 1099511627776 := root129_rdn_cert (1446599837041 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1446599837043 : Int)-1) * 328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000 < (432107538411306839859343392587471377113264896698321463799958202243067002026341946313623220689479565765508755080957693155588546144585620311964798845918574764853133239329238839443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93999166862074042310703493086684274235470974214461318517402111068047435305428481204675599520010243653121285226968736861700613899402975258271287594600931852703178747054043168767 rfl
  have hInt119 : (432107538411306839859343392587471377113264896698321463799958202243067002026341946313623220689479565765508755080957693155588546144585620311964798845918574764853133239329238839443 : Int) * 1099511627776 ≤ (1446599837043 : Int) * 328430330743227061098494788409099884135646670256550906513493200398413356990316123886844572000452403458680303741058288132614852191707456989199141420256985088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234431163881153018787791295322415609900175696042089587996091089330365921684887642682168972480442159805559018514089551270914238292304481730927853825656053235296821252945956831232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2))))) + ((q11EdgeS004G006082P01LogUp - q11EdgeS004G006082P01LogDown) / q11EdgeS004G006082P01LogDown)) + ((q11EdgeS004G006082P01LogK : Rat) * L2.hi))) = N3.frac (1446599837043) 1099511627776 := root129_rup_cert (1446599837043 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G006082P01LogPositive.lo = N3.frac (1446599837041) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G006082P01LogPositive.hi = N3.frac (1446599837043) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1446599837041 : Int) * 1099511627776 = (1446599837041 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2))))) + ((q11EdgeS004G006082P01LogK : Rat) * L2.lo))) = q11EdgeS004G006082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1446599837043 : Int) * 1099511627776 = (1446599837043 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G006082P01LogY * q11EdgeS004G006082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G006082P01LogY) * q11EdgeS004G006082P01LogP6) / ((1 : Rat) - (q11EdgeS004G006082P01LogY ^ 2))))) + ((q11EdgeS004G006082P01LogUp - q11EdgeS004G006082P01LogDown) / q11EdgeS004G006082P01LogDown)) + ((q11EdgeS004G006082P01LogK : Rat) * L2.hi))) = q11EdgeS004G006082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G006082P01LogValue : QI := ⟨((1446599837041 : Rat) / 1099511627776), ((1446599837043 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082P01LogValue_exact : logI q11EdgeS004G006082P01LogArgument = q11EdgeS004G006082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082P01LogArgument q11EdgeS004G006082P01LogK q11EdgeS004G006082P01LogPositive q11EdgeS004G006082P01LogValue q11EdgeS004G006082P01LogK_exact q11EdgeS004G006082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P01LogArgument = N3.frac (1717279526149451946665549920711959578756449) (460734409809578017100914447678437006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (460734409809578017100914447678437006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460734409809578017100914447678437006249999 rfl
  have hInt7 : (0 : Int) * 460734409809578017100914447678437006250000 < (1717279526149451946665549920711959578756449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1717279526149451946665549920711959578756448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P01LogPositive.lo = N3.frac (1446599837041) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G006082P01LogPositive.hi = N3.frac (1446599837043) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G006082P01LogValue.lo = N3.frac (1446599837041) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G006082P01LogValue.hi = N3.frac (1446599837043) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1446599837041 : Int) * 1099511627776 = (1446599837041 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G006082P01LogPositive.lo = q11EdgeS004G006082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1446599837043 : Int) * 1099511627776 = (1446599837043 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G006082P01LogPositive.hi = q11EdgeS004G006082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082P01AtanMagnitude : Rat := ((1241382792007733576143 : Rat) / 419819353837500000000)
def q11EdgeS004G006082P01AtanReduced : Rat := ((419819353837500000000 : Rat) / 1241382792007733576143)
def q11EdgeS004G006082P01AtanRatio : Rat := ((437894623342266423857 : Rat) / 5385350521868434304572)
def q11EdgeS004G006082P01AtanDown : Rat := ((89403693993 : Rat) / 1099511627776)
def q11EdgeS004G006082P01AtanUp : Rat := ((44701846997 : Rat) / 549755813888)
def q11EdgeS004G006082P01AtanIndex : Nat := 1
theorem q11EdgeS004G006082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082P01AtanArgument = q11EdgeS004G006082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082P01AtanArgument = N3.frac (1241382792007733576143) (419819353837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (419819353837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419819353837499999999 rfl
  have hInt5 : (0 : Int) * 419819353837500000000 ≤ (1241382792007733576143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1241382792007733576143 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082P01AtanMagnitude = N3.frac (1241382792007733576143) (419819353837500000000) := rfl
  have hInt8 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1241382792007733576143 : Int) * 419819353837500000000 = (1241382792007733576143 : Int) * 419819353837500000000 := rfl
  have hBridge11 : q11EdgeS004G006082P01AtanArgument = q11EdgeS004G006082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082P01AtanMagnitude = q11EdgeS004G006082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G006082P01AtanMagnitude = N3.frac (1241382792007733576143) (419819353837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (419819353837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419819353837499999999 rfl
  have hInt5 : (1 : Int) * 419819353837500000000 < (1241382792007733576143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821563438170233576142 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (419819353837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1241382792007733576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1241382792007733576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 419819353837500000000 * (1241382792007733576143 : Int) = (419819353837500000000 : Int) * 1 * (1241382792007733576143 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082P01AtanMagnitude) = N3.frac (419819353837500000000) (1241382792007733576143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082P01AtanReduced = N3.frac (419819353837500000000) (1241382792007733576143) := rfl
  have hInt14 : (1241382792007733576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1241382792007733576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (419819353837500000000 : Int) * 1241382792007733576143 = (419819353837500000000 : Int) * 1241382792007733576143 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082P01AtanMagnitude) = q11EdgeS004G006082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082P01AtanIndex_exact : atIdx q11EdgeS004G006082P01AtanReduced = q11EdgeS004G006082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G006082P01AtanReduced = N3.frac (419819353837500000000) (1241382792007733576143) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1241382792007733576143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1241382792007733576142 rfl
  have hInt12 : (1 : Int) * 1241382792007733576143 ≤ (419819353837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2117172038692266423857 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1241382792007733576143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1241382792007733576142 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (419819353837500000000 : Int) * 8 < (3 : Int) * 1241382792007733576143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365593545323200728428 rfl
  have hBridge25 : q11EdgeS004G006082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G006082P01AtanIndex]
theorem q11EdgeS004G006082P01AtanRatio_exact : (q11EdgeS004G006082P01AtanReduced - (q11EdgeS004G006082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082P01AtanReduced * ((q11EdgeS004G006082P01AtanIndex : Rat) / 4)) = q11EdgeS004G006082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G006082P01AtanReduced = N3.frac (419819353837500000000) (1241382792007733576143) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G006082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G006082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1241382792007733576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4965531168030934304572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((419819353837500000000 : Int) * 4 - (1 : Int) * 1241382792007733576143) * (4965531168030934304572 : Int) = (437894623342266423857 : Int) * 1241382792007733576143 * 4 := rfl
  have hBridge16 : (q11EdgeS004G006082P01AtanReduced - ((q11EdgeS004G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (437894623342266423857) (4965531168030934304572) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1241382792007733576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1241382792007733576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (419819353837500000000 : Int) * (1 : Int) * (1241382792007733576143 : Int) = (104954838459375000000 : Int) * 1241382792007733576143 * 4 := rfl
  have hBridge22 : (q11EdgeS004G006082P01AtanReduced * ((q11EdgeS004G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (104954838459375000000) (1241382792007733576143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1241382792007733576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1241382792007733576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1241382792007733576143 + (104954838459375000000 : Int) * 1) * (1241382792007733576143 : Int) = (1346337630467108576143 : Int) * 1 * 1241382792007733576143 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082P01AtanReduced * ((q11EdgeS004G006082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1346337630467108576143) (1241382792007733576143) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4965531168030934304572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1241382792007733576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5385350521868434304572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1346337630467108576143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (437894623342266423857 : Int) * 1241382792007733576143 * (5385350521868434304572 : Int) = (437894623342266423857 : Int) * 4965531168030934304572 * (1346337630467108576143 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P01AtanReduced - ((q11EdgeS004G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P01AtanReduced * ((q11EdgeS004G006082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (437894623342266423857) (5385350521868434304572) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082P01AtanRatio = N3.frac (437894623342266423857) (5385350521868434304572) := rfl
  have hInt35 : (5385350521868434304572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5385350521868434304572 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (437894623342266423857 : Int) * 5385350521868434304572 = (437894623342266423857 : Int) * 5385350521868434304572 := rfl
  have hBridge38 : ((q11EdgeS004G006082P01AtanReduced - ((q11EdgeS004G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P01AtanReduced * ((q11EdgeS004G006082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082P01AtanDown_exact : rdn q11EdgeS004G006082P01AtanRatio = q11EdgeS004G006082P01AtanDown := by
  have hBridge1 : q11EdgeS004G006082P01AtanRatio = N3.frac (437894623342266423857) (5385350521868434304572) := rfl
  have hInt2 : 0 < (5385350521868434304572 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (89403693993 : Int) * 5385350521868434304572 ≤ (437894623342266423857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3245406104101581416036 rfl
  have hInt4 : (437894623342266423857 : Int) * 1099511627776 < ((89403693993 : Int)+1) * 5385350521868434304572 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2139944417766852888535 rfl
  have hBridge5 : (rdn q11EdgeS004G006082P01AtanRatio) = N3.frac (89403693993) 1099511627776 := root129_rdn_cert (89403693993 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89403693993 : Int) * 1099511627776 = (89403693993 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082P01AtanRatio) = q11EdgeS004G006082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082P01AtanUp_exact : rup q11EdgeS004G006082P01AtanRatio = q11EdgeS004G006082P01AtanUp := by
  have hBridge1 : q11EdgeS004G006082P01AtanRatio = N3.frac (437894623342266423857) (5385350521868434304572) := rfl
  have hInt2 : 0 < (5385350521868434304572 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((89403693994 : Int)-1) * 5385350521868434304572 < (437894623342266423857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3245406104101581416035 rfl
  have hInt4 : (437894623342266423857 : Int) * 1099511627776 ≤ (89403693994 : Int) * 5385350521868434304572 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2139944417766852888536 rfl
  have hBridge5 : (rup q11EdgeS004G006082P01AtanRatio) = N3.frac (89403693994) 1099511627776 := root129_rup_cert (89403693994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P01AtanUp = N3.frac (44701846997) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89403693994 : Int) * 549755813888 = (44701846997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082P01AtanRatio) = q11EdgeS004G006082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082P01AtanH0 : Rat := ((991983820580266007923246038631693804591398628559962386152464524364652531132510450480448883410463060843762810300477129417837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G006082P01AtanH1 : Rat := ((819108051820205893998337358596448743409137058876220064429047647186467388696642772718262592631322281 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G006082P01AtanH2 : Rat := ((135408010422318699363498978832158181443638673047951245145258016938710769357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G006082P01AtanH3 : Rat := ((15994293162374941647208034914673604624389292016871 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G006082P01AtanH4 : Rat := ((13226246831264575063211495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G006082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P01AtanP1 : Rat := ((7993020499593984284049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G006082P01AtanP2 : Rat := ((63888376706929666118327808770599203115834401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G006082P01AtanP3 : Rat := ((510661104704271628332338361131444975427620389225874925693229769649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G006082P01AtanP4 : Rat := ((4081724678246553128793927914154711947354200415182990516790173365405019194582414455028801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G006082P01AtanP5 : Rat := ((32625309026923358845235866709475627011590035241380965350251786562884503499794397675164258097987769869659895249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G006082P01AtanP6 : Rat := ((260774763857787070976137699267752101926481136063185141620925596410134373006731973230548068291126627134293616857037816177605601583201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G006082P01AtanH6_exact : hsum (-q11EdgeS004G006082P01AtanDown ^ 2) 6 0 = q11EdgeS004G006082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge8 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (-7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082P01AtanH5_exact : hsum (-q11EdgeS004G006082P01AtanDown ^ 2) 5 1 = q11EdgeS004G006082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge8 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (-7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7993020499593984284049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH6)) = q11EdgeS004G006082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P01AtanDown ^ 2) 5 0 q11EdgeS004G006082P01AtanH6 q11EdgeS004G006082P01AtanH5 q11EdgeS004G006082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_07660db75b918425 : q11EdgeS004G006082P01AtanH4 = N3.frac (13226246831264575063211495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanH4_exact : hsum (-q11EdgeS004G006082P01AtanDown ^ 2) 4 2 = q11EdgeS004G006082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge8 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (-7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P01AtanH4 = N3.frac (13226246831264575063211495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07660db75b918425
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7993020499593984284049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7993020499593984284049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH5) = N3.frac (-7993020499593984284049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7993020499593984284049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13226246831264575063211495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH5)) = N3.frac (13226246831264575063211495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13226246831264575063211495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13226246831264575063211495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH5)) = q11EdgeS004G006082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P01AtanDown ^ 2) 4 1 q11EdgeS004G006082P01AtanH5 q11EdgeS004G006082P01AtanH4 q11EdgeS004G006082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7764960e6fd60bc : q11EdgeS004G006082P01AtanH3 = N3.frac (15994293162374941647208034914673604624389292016871) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanH3_exact : hsum (-q11EdgeS004G006082P01AtanDown ^ 2) 3 3 = q11EdgeS004G006082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge8 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (-7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P01AtanH3 = N3.frac (15994293162374941647208034914673604624389292016871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7764960e6fd60bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P01AtanH4 = N3.frac (13226246831264575063211495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07660db75b918425
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7993020499593984284049 : Int) * (13226246831264575063211495 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11746406894998636147499749315072655975137993695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH4) = N3.frac (-11746406894998636147499749315072655975137993695) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11746406894998636147499749315072655975137993695 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15994293162374941647208034914673604624389292016871 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH4)) = N3.frac (15994293162374941647208034914673604624389292016871) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15994293162374941647208034914673604624389292016871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15994293162374941647208034914673604624389292016871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH4)) = q11EdgeS004G006082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P01AtanDown ^ 2) 3 2 q11EdgeS004G006082P01AtanH4 q11EdgeS004G006082P01AtanH3 q11EdgeS004G006082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bb21fff2b92edf41 : q11EdgeS004G006082P01AtanH2 = N3.frac (135408010422318699363498978832158181443638673047951245145258016938710769357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanH2_exact : hsum (-q11EdgeS004G006082P01AtanDown ^ 2) 2 4 = q11EdgeS004G006082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge8 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (-7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P01AtanH2 = N3.frac (135408010422318699363498978832158181443638673047951245145258016938710769357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb21fff2b92edf41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P01AtanH3 = N3.frac (15994293162374941647208034914673604624389292016871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7764960e6fd60bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7993020499593984284049 : Int) * (15994293162374941647208034914673604624389292016871 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-127842713123378802882985745009308855015517402294282926021132112164190679 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH3) = N3.frac (-127842713123378802882985745009308855015517402294282926021132112164190679) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-127842713123378802882985745009308855015517402294282926021132112164190679 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135408010422318699363498978832158181443638673047951245145258016938710769357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH3)) = N3.frac (135408010422318699363498978832158181443638673047951245145258016938710769357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135408010422318699363498978832158181443638673047951245145258016938710769357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135408010422318699363498978832158181443638673047951245145258016938710769357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH3)) = q11EdgeS004G006082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P01AtanDown ^ 2) 2 3 q11EdgeS004G006082P01AtanH3 q11EdgeS004G006082P01AtanH2 q11EdgeS004G006082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6a3a7c70d7f6d9f3 : q11EdgeS004G006082P01AtanH1 = N3.frac (819108051820205893998337358596448743409137058876220064429047647186467388696642772718262592631322281) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanH1_exact : hsum (-q11EdgeS004G006082P01AtanDown ^ 2) 1 5 = q11EdgeS004G006082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge8 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (-7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P01AtanH1 = N3.frac (819108051820205893998337358596448743409137058876220064429047647186467388696642772718262592631322281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a3a7c70d7f6d9f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P01AtanH2 = N3.frac (135408010422318699363498978832158181443638673047951245145258016938710769357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bb21fff2b92edf41
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7993020499593984284049 : Int) * (135408010422318699363498978832158181443638673047951245145258016938710769357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1082319003114829241248666092942940237634727410363750666854457275029068576301279680192603613086493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH2) = N3.frac (-1082319003114829241248666092942940237634727410363750666854457275029068576301279680192603613086493) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1082319003114829241248666092942940237634727410363750666854457275029068576301279680192603613086493 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819108051820205893998337358596448743409137058876220064429047647186467388696642772718262592631322281 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH2)) = N3.frac (819108051820205893998337358596448743409137058876220064429047647186467388696642772718262592631322281) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819108051820205893998337358596448743409137058876220064429047647186467388696642772718262592631322281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819108051820205893998337358596448743409137058876220064429047647186467388696642772718262592631322281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH2)) = q11EdgeS004G006082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P01AtanDown ^ 2) 1 4 q11EdgeS004G006082P01AtanH2 q11EdgeS004G006082P01AtanH1 q11EdgeS004G006082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_996b084da3f130fc : q11EdgeS004G006082P01AtanH0 = N3.frac (991983820580266007923246038631693804591398628559962386152464524364652531132510450480448883410463060843762810300477129417837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanH0_exact : hsum (-q11EdgeS004G006082P01AtanDown ^ 2) 0 6 = q11EdgeS004G006082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge8 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (-7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P01AtanH0 = N3.frac (991983820580266007923246038631693804591398628559962386152464524364652531132510450480448883410463060843762810300477129417837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_996b084da3f130fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P01AtanH1 = N3.frac (819108051820205893998337358596448743409137058876220064429047647186467388696642772718262592631322281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a3a7c70d7f6d9f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7993020499593984284049 : Int) * (819108051820205893998337358596448743409137058876220064429047647186467388696642772718262592631322281 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2182382483193799094282842589465767025538101679288666287339327903496803343973409451964577602390004259059910909030655531923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH1) = N3.frac (-2182382483193799094282842589465767025538101679288666287339327903496803343973409451964577602390004259059910909030655531923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2182382483193799094282842589465767025538101679288666287339327903496803343973409451964577602390004259059910909030655531923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991983820580266007923246038631693804591398628559962386152464524364652531132510450480448883410463060843762810300477129417837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH1)) = N3.frac (991983820580266007923246038631693804591398628559962386152464524364652531132510450480448883410463060843762810300477129417837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991983820580266007923246038631693804591398628559962386152464524364652531132510450480448883410463060843762810300477129417837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991983820580266007923246038631693804591398628559962386152464524364652531132510450480448883410463060843762810300477129417837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P01AtanDown ^ 2)) * q11EdgeS004G006082P01AtanH1)) = q11EdgeS004G006082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P01AtanDown ^ 2) 0 5 q11EdgeS004G006082P01AtanH1 q11EdgeS004G006082P01AtanH0 q11EdgeS004G006082P01AtanH1_exact hBridge33
theorem q11EdgeS004G006082P01AtanP0_exact : (q11EdgeS004G006082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G006082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_494746a7a2234b81 : q11EdgeS004G006082P01AtanP1 = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanP1_exact : (q11EdgeS004G006082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G006082P01AtanP1 = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_494746a7a2234b81
  have hBridge2 : q11EdgeS004G006082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge10 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7993020499593984284049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P01AtanP0 * (q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7993020499593984284049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7993020499593984284049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P01AtanP0 * (q11EdgeS004G006082P01AtanDown ^ 2)) = q11EdgeS004G006082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01AtanDown ^ 2) 0 q11EdgeS004G006082P01AtanP0 q11EdgeS004G006082P01AtanP1 q11EdgeS004G006082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89e32328a36f6048 : q11EdgeS004G006082P01AtanP2 = N3.frac (63888376706929666118327808770599203115834401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanP2_exact : (q11EdgeS004G006082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G006082P01AtanP2 = N3.frac (63888376706929666118327808770599203115834401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89e32328a36f6048
  have hBridge2 : q11EdgeS004G006082P01AtanP1 = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_494746a7a2234b81
  have hBridge3 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge10 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7993020499593984284049 : Int) * (7993020499593984284049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (63888376706929666118327808770599203115834401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P01AtanP1 * (q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (63888376706929666118327808770599203115834401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63888376706929666118327808770599203115834401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (63888376706929666118327808770599203115834401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P01AtanP1 * (q11EdgeS004G006082P01AtanDown ^ 2)) = q11EdgeS004G006082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01AtanDown ^ 2) 1 q11EdgeS004G006082P01AtanP1 q11EdgeS004G006082P01AtanP2 q11EdgeS004G006082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_15d7db5182d8c910 : q11EdgeS004G006082P01AtanP3 = N3.frac (510661104704271628332338361131444975427620389225874925693229769649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanP3_exact : (q11EdgeS004G006082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G006082P01AtanP3 = N3.frac (510661104704271628332338361131444975427620389225874925693229769649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15d7db5182d8c910
  have hBridge2 : q11EdgeS004G006082P01AtanP2 = N3.frac (63888376706929666118327808770599203115834401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_89e32328a36f6048
  have hBridge3 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge10 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63888376706929666118327808770599203115834401 : Int) * (7993020499593984284049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (510661104704271628332338361131444975427620389225874925693229769649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P01AtanP2 * (q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (510661104704271628332338361131444975427620389225874925693229769649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (510661104704271628332338361131444975427620389225874925693229769649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (510661104704271628332338361131444975427620389225874925693229769649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P01AtanP2 * (q11EdgeS004G006082P01AtanDown ^ 2)) = q11EdgeS004G006082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01AtanDown ^ 2) 2 q11EdgeS004G006082P01AtanP2 q11EdgeS004G006082P01AtanP3 q11EdgeS004G006082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b61f492ee4f0ef43 : q11EdgeS004G006082P01AtanP4 = N3.frac (4081724678246553128793927914154711947354200415182990516790173365405019194582414455028801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanP4_exact : (q11EdgeS004G006082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G006082P01AtanP4 = N3.frac (4081724678246553128793927914154711947354200415182990516790173365405019194582414455028801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b61f492ee4f0ef43
  have hBridge2 : q11EdgeS004G006082P01AtanP3 = N3.frac (510661104704271628332338361131444975427620389225874925693229769649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_15d7db5182d8c910
  have hBridge3 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge10 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (510661104704271628332338361131444975427620389225874925693229769649 : Int) * (7993020499593984284049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4081724678246553128793927914154711947354200415182990516790173365405019194582414455028801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P01AtanP3 * (q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (4081724678246553128793927914154711947354200415182990516790173365405019194582414455028801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4081724678246553128793927914154711947354200415182990516790173365405019194582414455028801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4081724678246553128793927914154711947354200415182990516790173365405019194582414455028801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P01AtanP3 * (q11EdgeS004G006082P01AtanDown ^ 2)) = q11EdgeS004G006082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01AtanDown ^ 2) 3 q11EdgeS004G006082P01AtanP3 q11EdgeS004G006082P01AtanP4 q11EdgeS004G006082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d69ea58456b6827b : q11EdgeS004G006082P01AtanP5 = N3.frac (32625309026923358845235866709475627011590035241380965350251786562884503499794397675164258097987769869659895249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanP5_exact : (q11EdgeS004G006082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G006082P01AtanP5 = N3.frac (32625309026923358845235866709475627011590035241380965350251786562884503499794397675164258097987769869659895249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d69ea58456b6827b
  have hBridge2 : q11EdgeS004G006082P01AtanP4 = N3.frac (4081724678246553128793927914154711947354200415182990516790173365405019194582414455028801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b61f492ee4f0ef43
  have hBridge3 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge10 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4081724678246553128793927914154711947354200415182990516790173365405019194582414455028801 : Int) * (7993020499593984284049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (32625309026923358845235866709475627011590035241380965350251786562884503499794397675164258097987769869659895249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P01AtanP4 * (q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (32625309026923358845235866709475627011590035241380965350251786562884503499794397675164258097987769869659895249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32625309026923358845235866709475627011590035241380965350251786562884503499794397675164258097987769869659895249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (32625309026923358845235866709475627011590035241380965350251786562884503499794397675164258097987769869659895249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P01AtanP4 * (q11EdgeS004G006082P01AtanDown ^ 2)) = q11EdgeS004G006082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01AtanDown ^ 2) 4 q11EdgeS004G006082P01AtanP4 q11EdgeS004G006082P01AtanP5 q11EdgeS004G006082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e9774a64cbdc6d96 : q11EdgeS004G006082P01AtanP6 = N3.frac (260774763857787070976137699267752101926481136063185141620925596410134373006731973230548068291126627134293616857037816177605601583201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanP6_exact : (q11EdgeS004G006082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G006082P01AtanP6 = N3.frac (260774763857787070976137699267752101926481136063185141620925596410134373006731973230548068291126627134293616857037816177605601583201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9774a64cbdc6d96
  have hBridge2 : q11EdgeS004G006082P01AtanP5 = N3.frac (32625309026923358845235866709475627011590035241380965350251786562884503499794397675164258097987769869659895249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d69ea58456b6827b
  have hBridge3 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (89403693993 : Int) * (89403693993 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7993020499593984284049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P01AtanDown ^ 2) = (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanDown) := pow_two q11EdgeS004G006082P01AtanDown
  have hBridge10 : (q11EdgeS004G006082P01AtanDown ^ 2) = N3.frac (7993020499593984284049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32625309026923358845235866709475627011590035241380965350251786562884503499794397675164258097987769869659895249 : Int) * (7993020499593984284049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (260774763857787070976137699267752101926481136063185141620925596410134373006731973230548068291126627134293616857037816177605601583201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P01AtanP5 * (q11EdgeS004G006082P01AtanDown ^ 2)) = N3.frac (260774763857787070976137699267752101926481136063185141620925596410134373006731973230548068291126627134293616857037816177605601583201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260774763857787070976137699267752101926481136063185141620925596410134373006731973230548068291126627134293616857037816177605601583201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (260774763857787070976137699267752101926481136063185141620925596410134373006731973230548068291126627134293616857037816177605601583201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P01AtanP5 * (q11EdgeS004G006082P01AtanDown ^ 2)) = q11EdgeS004G006082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P01AtanDown ^ 2) 5 q11EdgeS004G006082P01AtanP5 q11EdgeS004G006082P01AtanP6 q11EdgeS004G006082P01AtanP5_exact hBridge19
def q11EdgeS004G006082P01AtanSeries : QI := ⟨((1393808336098095737508131958650328743174484696142985185847191257416437576254307030721281682620734775577414977119407725856868719439231013625789508317842991421303 : Rat) / (5005 * 2 ^ 520)), ((1393808336113738040957399059360620688147335674683459005153488785627345730669252708232137004233627935823343380841647996666850388429239128903894754313271700678793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G006082P01AtanShifted : QI := ⟨((534280304147690639255235173847924016274859600252918198135884779605934617084509474277599935773918548985316625839264640274589134903331471283936361397171920249212124524690208711 : Rat) / (477313995361328125 * 2 ^ 520)), ((534280304149182405563411730721173608731327742956916400684744476174244915812399962627903486994411715793139980057151646162349586890457104234965284579217598489012762057076705337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G006082P01AtanPositive : QI := ⟨((2039205582346428364433584783486092886483053680813297661302786893456045879097011332106386062750020212149824111720387586549898103716179795254712912307295173082485562357606184903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2039205582347920130749953000355602573969229830733606930730068736744578947460583757105350188796016077031242849344320167590928649630334647283442401673846929518402154530285094969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G006082P01AtanValue : QI := ⟨((5345876959 : Rat) / 4294967296), ((684272250753 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c0dfd2d841bd00bb : q11EdgeS004G006082P01AtanSeries.lo = N3.frac (1393808336098095737508131958650328743174484696142985185847191257416437576254307030721281682620734775577414977119407725856868719439231013625789508317842991421303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7898b0dd9dc82769 : q11EdgeS004G006082P01AtanSeries.hi = N3.frac (1393808336113738040957399059360620688147335674683459005153488785627345730669252708232137004233627935823343380841647996666850388429239128903894754313271700678793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanSeries_exact : atser q11EdgeS004G006082P01AtanRatio = q11EdgeS004G006082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082P01AtanRatio q11EdgeS004G006082P01AtanDown q11EdgeS004G006082P01AtanUp q11EdgeS004G006082P01AtanH0 q11EdgeS004G006082P01AtanP6 q11EdgeS004G006082P01AtanSeries
    q11EdgeS004G006082P01AtanDown_exact q11EdgeS004G006082P01AtanUp_exact q11EdgeS004G006082P01AtanH0_exact q11EdgeS004G006082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P01AtanDown = N3.frac (89403693993) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G006082P01AtanUp = N3.frac (44701846997) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G006082P01AtanH0 = N3.frac (991983820580266007923246038631693804591398628559962386152464524364652531132510450480448883410463060843762810300477129417837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_996b084da3f130fc
  have hBridge7 : q11EdgeS004G006082P01AtanP6 = N3.frac (260774763857787070976137699267752101926481136063185141620925596410134373006731973230548068291126627134293616857037816177605601583201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e9774a64cbdc6d96
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (89403693993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89403693993 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G006082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (89403693993 : Int) * (991983820580266007923246038631693804591398628559962386152464524364652531132510450480448883410463060843762810300477129417837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (88687017941165117866909602269077409336963341387654747423165038979085687639143870048628631801707573706105910674777565660367357383953141 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanH0) = N3.frac (88687017941165117866909602269077409336963341387654747423165038979085687639143870048628631801707573706105910674777565660367357383953141) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (89403693993 : Int) * (260774763857787070976137699267752101926481136063185141620925596410134373006731973230548068291126627134293616857037816177605601583201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23314227189038431463702386670365169093617665271880001114381600026872672808304784663672987137177151409528597037699795345971636143387178533411593 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanP6) = N3.frac (23314227189038431463702386670365169093617665271880001114381600026872672808304784663672987137177151409528597037699795345971636143387178533411593) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23314227189038431463702386670365169093617665271880001114381600026872672808304784663672987137177151409528597037699795345971636143387178533411593 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23314227189038431463702386670365169093617665271880001114381600026872672808304784663672987137177151409528597037699795345971636143387178533411593 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanP6) / (13 : Rat)) = N3.frac (23314227189038431463702386670365169093617665271880001114381600026872672808304784663672987137177151409528597037699795345971636143387178533411593) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((88687017941165117866909602269077409336963341387654747423165038979085687639143870048628631801707573706105910674777565660367357383953141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23314227189038431463702386670365169093617665271880001114381600026872672808304784663672987137177151409528597037699795345971636143387178533411593 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1393808336098095737508131958650328743174484696142985185847191257416437576254307030721281682620734775577414977119407725856868719439231013625789508317842991421303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanH0) - ((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanP6) / (13 : Rat))) = N3.frac (1393808336098095737508131958650328743174484696142985185847191257416437576254307030721281682620734775577414977119407725856868719439231013625789508317842991421303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((88687017941165117866909602269077409336963341387654747423165038979085687639143870048628631801707573706105910674777565660367357383953141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23314227189038431463702386670365169093617665271880001114381600026872672808304784663672987137177151409528597037699795345971636143387178533411593 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1393808336098113689463067518242555794012220877323187271449450605017295650086327722679344077304925803777510603525993062876587748281647411785619916445313718347913 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanH0) + ((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanP6) / (13 : Rat))) = N3.frac (1393808336098113689463067518242555794012220877323187271449450605017295650086327722679344077304925803777510603525993062876587748281647411785619916445313718347913) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44701846997 : Int) * 1099511627776 - (89403693993 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G006082P01AtanUp - q11EdgeS004G006082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1393808336098113689463067518242555794012220877323187271449450605017295650086327722679344077304925803777510603525993062876587748281647411785619916445313718347913 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1393808336113738040957399059360620688147335674683459005153488785627345730669252708232137004233627935823343380841647996666850388429239128903894754313271700678793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanH0) + ((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P01AtanUp - q11EdgeS004G006082P01AtanDown)) = N3.frac (1393808336113738040957399059360620688147335674683459005153488785627345730669252708232137004233627935823343380841647996666850388429239128903894754313271700678793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G006082P01AtanSeries.lo = N3.frac (1393808336098095737508131958650328743174484696142985185847191257416437576254307030721281682620734775577414977119407725856868719439231013625789508317842991421303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0dfd2d841bd00bb
  have hBridge52 : q11EdgeS004G006082P01AtanSeries.hi = N3.frac (1393808336113738040957399059360620688147335674683459005153488785627345730669252708232137004233627935823343380841647996666850388429239128903894754313271700678793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7898b0dd9dc82769
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1393808336098095737508131958650328743174484696142985185847191257416437576254307030721281682620734775577414977119407725856868719439231013625789508317842991421303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1393808336098095737508131958650328743174484696142985185847191257416437576254307030721281682620734775577414977119407725856868719439231013625789508317842991421303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanH0) - ((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanP6) / (13 : Rat))) = q11EdgeS004G006082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1393808336113738040957399059360620688147335674683459005153488785627345730669252708232137004233627935823343380841647996666850388429239128903894754313271700678793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1393808336113738040957399059360620688147335674683459005153488785627345730669252708232137004233627935823343380841647996666850388429239128903894754313271700678793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanH0) + ((q11EdgeS004G006082P01AtanDown * q11EdgeS004G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P01AtanUp - q11EdgeS004G006082P01AtanDown)) = q11EdgeS004G006082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d71288c37b09e175 : q11EdgeS004G006082P01AtanShifted.lo = N3.frac (534280304147690639255235173847924016274859600252918198135884779605934617084509474277599935773918548985316625839264640274589134903331471283936361397171920249212124524690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_686c34aba335cb10 : q11EdgeS004G006082P01AtanShifted.hi = N3.frac (534280304149182405563411730721173608731327742956916400684744476174244915812399962627903486994411715793139980057151646162349586890457104234965284579217598489012762057076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanShifted_exact : atanS q11EdgeS004G006082P01AtanReduced = q11EdgeS004G006082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082P01AtanReduced q11EdgeS004G006082P01AtanRatio q11EdgeS004G006082P01AtanIndex q11EdgeS004G006082P01AtanSeries q11EdgeS004G006082P01AtanShifted
    q11EdgeS004G006082P01AtanIndex_exact q11EdgeS004G006082P01AtanRatio_exact q11EdgeS004G006082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082P01AtanSeries.lo = N3.frac (1393808336098095737508131958650328743174484696142985185847191257416437576254307030721281682620734775577414977119407725856868719439231013625789508317842991421303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0dfd2d841bd00bb
  have hBridge9 : q11EdgeS004G006082P01AtanSeries.hi = N3.frac (1393808336113738040957399059360620688147335674683459005153488785627345730669252708232137004233627935823343380841647996666850388429239128903894754313271700678793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7898b0dd9dc82769
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1393808336098095737508131958650328743174484696142985185847191257416437576254307030721281682620734775577414977119407725856868719439231013625789508317842991421303 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (534280304147690639255235173847924016274859600252918198135884779605934617084509474277599935773918548985316625839264640274589134903331471283936361397171920249212124524690208711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G006082P01AtanSeries.lo) = N3.frac (534280304147690639255235173847924016274859600252918198135884779605934617084509474277599935773918548985316625839264640274589134903331471283936361397171920249212124524690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1393808336113738040957399059360620688147335674683459005153488785627345730669252708232137004233627935823343380841647996666850388429239128903894754313271700678793 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (534280304149182405563411730721173608731327742956916400684744476174244915812399962627903486994411715793139980057151646162349586890457104234965284579217598489012762057076705337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G006082P01AtanSeries.hi) = N3.frac (534280304149182405563411730721173608731327742956916400684744476174244915812399962627903486994411715793139980057151646162349586890457104234965284579217598489012762057076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082P01AtanShifted.lo = N3.frac (534280304147690639255235173847924016274859600252918198135884779605934617084509474277599935773918548985316625839264640274589134903331471283936361397171920249212124524690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d71288c37b09e175
  have hBridge21 : q11EdgeS004G006082P01AtanShifted.hi = N3.frac (534280304149182405563411730721173608731327742956916400684744476174244915812399962627903486994411715793139980057151646162349586890457104234965284579217598489012762057076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_686c34aba335cb10
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (534280304147690639255235173847924016274859600252918198135884779605934617084509474277599935773918548985316625839264640274589134903331471283936361397171920249212124524690208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (534280304147690639255235173847924016274859600252918198135884779605934617084509474277599935773918548985316625839264640274589134903331471283936361397171920249212124524690208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G006082P01AtanSeries.lo) = q11EdgeS004G006082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (534280304149182405563411730721173608731327742956916400684744476174244915812399962627903486994411715793139980057151646162349586890457104234965284579217598489012762057076705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (534280304149182405563411730721173608731327742956916400684744476174244915812399962627903486994411715793139980057151646162349586890457104234965284579217598489012762057076705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G006082P01AtanSeries.hi) = q11EdgeS004G006082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6f5908aa367e2b6f : q11EdgeS004G006082P01AtanPositive.lo = N3.frac (2039205582346428364433584783486092886483053680813297661302786893456045879097011332106386062750020212149824111720387586549898103716179795254712912307295173082485562357606184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa85296220fd9199 : q11EdgeS004G006082P01AtanPositive.hi = N3.frac (2039205582347920130749953000355602573969229830733606930730068736744578947460583757105350188796016077031242849344320167590928649630334647283442401673846929518402154530285094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P01AtanPositive_exact : atanP q11EdgeS004G006082P01AtanMagnitude = q11EdgeS004G006082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082P01AtanMagnitude q11EdgeS004G006082P01AtanReduced q11EdgeS004G006082P01AtanShifted q11EdgeS004G006082P01AtanPositive
    q11EdgeS004G006082P01AtanReduced_exact q11EdgeS004G006082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P01AtanMagnitude = N3.frac (1241382792007733576143) (419819353837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (419819353837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419819353837499999999 rfl
  have hInt7 : (1 : Int) * 419819353837500000000 < (1241382792007733576143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821563438170233576142 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082P01AtanShifted.lo = N3.frac (534280304147690639255235173847924016274859600252918198135884779605934617084509474277599935773918548985316625839264640274589134903331471283936361397171920249212124524690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d71288c37b09e175
  have hBridge24 : q11EdgeS004G006082P01AtanShifted.hi = N3.frac (534280304149182405563411730721173608731327742956916400684744476174244915812399962627903486994411715793139980057151646162349586890457104234965284579217598489012762057076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_686c34aba335cb10
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (534280304149182405563411730721173608731327742956916400684744476174244915812399962627903486994411715793139980057151646162349586890457104234965284579217598489012762057076705337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2039205582346428364433584783486092886483053680813297661302786893456045879097011332106386062750020212149824111720387586549898103716179795254712912307295173082485562357606184903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P01AtanShifted.hi) = N3.frac (2039205582346428364433584783486092886483053680813297661302786893456045879097011332106386062750020212149824111720387586549898103716179795254712912307295173082485562357606184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (534280304147690639255235173847924016274859600252918198135884779605934617084509474277599935773918548985316625839264640274589134903331471283936361397171920249212124524690208711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2039205582347920130749953000355602573969229830733606930730068736744578947460583757105350188796016077031242849344320167590928649630334647283442401673846929518402154530285094969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P01AtanShifted.lo) = N3.frac (2039205582347920130749953000355602573969229830733606930730068736744578947460583757105350188796016077031242849344320167590928649630334647283442401673846929518402154530285094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082P01AtanPositive.lo = N3.frac (2039205582346428364433584783486092886483053680813297661302786893456045879097011332106386062750020212149824111720387586549898103716179795254712912307295173082485562357606184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f5908aa367e2b6f
  have hBridge46 : q11EdgeS004G006082P01AtanPositive.hi = N3.frac (2039205582347920130749953000355602573969229830733606930730068736744578947460583757105350188796016077031242849344320167590928649630334647283442401673846929518402154530285094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa85296220fd9199
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2039205582346428364433584783486092886483053680813297661302786893456045879097011332106386062750020212149824111720387586549898103716179795254712912307295173082485562357606184903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2039205582346428364433584783486092886483053680813297661302786893456045879097011332106386062750020212149824111720387586549898103716179795254712912307295173082485562357606184903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P01AtanShifted.hi) = q11EdgeS004G006082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2039205582347920130749953000355602573969229830733606930730068736744578947460583757105350188796016077031242849344320167590928649630334647283442401673846929518402154530285094969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2039205582347920130749953000355602573969229830733606930730068736744578947460583757105350188796016077031242849344320167590928649630334647283442401673846929518402154530285094969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P01AtanShifted.lo) = q11EdgeS004G006082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082P01AtanValue_exact : atanI q11EdgeS004G006082P01AtanArgument = q11EdgeS004G006082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082P01AtanArgument q11EdgeS004G006082P01AtanMagnitude q11EdgeS004G006082P01AtanPositive q11EdgeS004G006082P01AtanValue
    q11EdgeS004G006082P01AtanMagnitude_exact q11EdgeS004G006082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P01AtanArgument = N3.frac (1241382792007733576143) (419819353837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (419819353837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419819353837499999999 rfl
  have hInt7 : (0 : Int) * 419819353837500000000 ≤ (1241382792007733576143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1241382792007733576143 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P01AtanPositive.lo = N3.frac (2039205582346428364433584783486092886483053680813297661302786893456045879097011332106386062750020212149824111720387586549898103716179795254712912307295173082485562357606184903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f5908aa367e2b6f
  have hBridge10 : q11EdgeS004G006082P01AtanPositive.hi = N3.frac (2039205582347920130749953000355602573969229830733606930730068736744578947460583757105350188796016077031242849344320167590928649630334647283442401673846929518402154530285094969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa85296220fd9199
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1368544501504 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2039205582346428364433584783486092886483053680813297661302786893456045879097011332106386062750020212149824111720387586549898103716179795254712912307295173082485562357606184903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1221409166265588228965769689588308970053485746528405641396334061355478513887652974475348830356143702284560186276949553226506716481256310548342868057397431830328577462766665728 rfl
  have hInt13 : (2039205582346428364433584783486092886483053680813297661302786893456045879097011332106386062750020212149824111720387586549898103716179795254712912307295173082485562357606184903 : Int) * 1099511627776 < ((1368544501504 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 416922832986430776975831753673904405630943597516148285740053268376636451212886640243727850852971328369458599128894262313606520419959328674848060001085256169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G006082P01AtanPositive.lo) = N3.frac (1368544501504) 1099511627776 := root129_rdn_cert (1368544501504 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1368544501506 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2039205582347920130749953000355602573969229830733606930730068736744578947460583757105350188796016077031242849344320167590928649630334647283442401673846929518402154530285094969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1223291577784994745809347717252691691116913911815862491564681563258769141865834702418424191880698092787708115775637920296700793016817441915756787005451234179257458715938258943 rfl
  have hInt17 : (2039205582347920130749953000355602573969229830733606930730068736744578947460583757105350188796016077031242849344320167590928649630334647283442401673846929518402154530285094969 : Int) * 1099511627776 ≤ (1368544501506 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 415040421467024260132253726009521684567515432228691435571705766473345823234704912300652489328416937866310669630205895243412443884398197307434141053031453820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G006082P01AtanPositive.hi) = N3.frac (1368544501506) 1099511627776 := root129_rup_cert (1368544501506 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082P01AtanValue.lo = N3.frac (5345876959) (4294967296) := rfl
  have hBridge20 : q11EdgeS004G006082P01AtanValue.hi = N3.frac (684272250753) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1368544501504 : Int) * 4294967296 = (5345876959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082P01AtanPositive.lo) = q11EdgeS004G006082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1368544501506 : Int) * 549755813888 = (684272250753 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082P01AtanPositive.hi) = q11EdgeS004G006082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082P01 : EV := ⟨⟨((158401316453 : Rat) / 1099511627776), ((158401316457 : Rat) / 1099511627776)⟩, ⟨((1446599837041 : Rat) / 2199023255552), ((1446599837043 : Rat) / 2199023255552)⟩, ⟨((5345876959 : Rat) / 4294967296), ((684272250753 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G006082P01AtU_exact : edge q11EdgeS004G006082P01U q11EdgeS004G006082Y = q11EdgeS004G006082P01 := by
  refine q11Edge082_exact q11EdgeS004G006082P01U q11EdgeS004G006082Y q11EdgeS004G006082P01LogArgument q11EdgeS004G006082P01AtanArgument q11EdgeS004G006082P01LogValue q11EdgeS004G006082P01AtanValue q11EdgeS004G006082P01
    q11EdgeS004G006082P01LogArgument_exact q11EdgeS004G006082P01AtanArgument_exact q11EdgeS004G006082P01LogValue_exact q11EdgeS004G006082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P01U = N3.frac (1241382792007733576143) (678774196481847722500) := rfl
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
  have hInt17 : 0 < (678774196481847722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678774196481847722499 rfl
  have hInt18 : (0 : Int) * 678774196481847722500 ≤ (1241382792007733576143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1241382792007733576143 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082P01LogValue.lo = N3.frac (1446599837041) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G006082P01LogValue.hi = N3.frac (1446599837043) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1446599837041 : Int) * (2199023255552 : Int) = (1446599837041 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.lo) = N3.frac (1446599837041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1446599837043 : Int) * (2199023255552 : Int) = (1446599837043 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.hi) = N3.frac (1446599837043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082P01AtanValue.lo = N3.frac (5345876959) (4294967296) := rfl
  have hBridge37 : q11EdgeS004G006082P01AtanValue.hi = N3.frac (684272250753) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1446599837041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-752423418511 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.lo) - (1 : Rat)) = N3.frac (-752423418511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1241382792007733576143 : Int) * (-752423418511 : Int) * (1492640243332205683604266680320000 : Int) = (-934045484043188586510831174183073 : Int) * 678774196481847722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.lo) - (1 : Rat))) = N3.frac (-934045484043188586510831174183073) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (18220706095363838911184896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (5345876959 : Int) * (18220706095363838911184896 : Int) = (14026891316388496751015625 : Int) * 271509678592739089 * 4294967296 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082P01AtanValue.lo) = N3.frac (14026891316388496751015625) (18220706095363838911184896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (18220706095363838911184896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-934045484043188586510831174183073 : Int) * 18220706095363838911184896 + (14026891316388496751015625 : Int) * 1492640243332205683604266680320000) * (1492640243332205683604266680320000 : Int) = (215037452595357067332368825816927 : Int) * 1492640243332205683604266680320000 * 18220706095363838911184896 := rfl
  have hBridge57 : ((q11EdgeS004G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P01AtanValue.lo)) = N3.frac (215037452595357067332368825816927) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1446599837043 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-752423418509 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.hi) - (1 : Rat)) = N3.frac (-752423418509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (678774196481847722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1241382792007733576143 : Int) * (-752423418509 : Int) * (1492640243332205683604266680320000 : Int) = (-934045484040705820926815707030787 : Int) * 678774196481847722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.hi) - (1 : Rat))) = N3.frac (-934045484040705820926815707030787) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (684272250753 : Int) * (2332250380206571380631666688 : Int) = (1795442088500351455091484375 : Int) * 271509678592739089 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082P01AtanValue.hi) = N3.frac (1795442088500351455091484375) (2332250380206571380631666688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2332250380206571380631666688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-934045484040705820926815707030787 : Int) * 2332250380206571380631666688 + (1795442088500351455091484375 : Int) * 1492640243332205683604266680320000) * (1492640243332205683604266680320000 : Int) = (215037452599519110331734292969213 : Int) * 1492640243332205683604266680320000 * 2332250380206571380631666688 := rfl
  have hBridge77 : ((q11EdgeS004G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P01AtanValue.hi)) = N3.frac (215037452599519110331734292969213) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1492640243332205683604266680320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (158401316453 : Int) * 1492640243332205683604266680320000 ≤ (215037452595357067332368825816927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1377849267473841637595111439204352 rfl
  have hInt80 : (215037452595357067332368825816927 : Int) * 1099511627776 < ((158401316453 : Int)+1) * 1492640243332205683604266680320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114790975858364046009155241115647 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P01AtanValue.lo))) = N3.frac (158401316453) 1099511627776 := root129_rdn_cert (158401316453 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1492640243332205683604266680320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((158401316457 : Int)-1) * 1492640243332205683604266680320000 < (215037452599519110331734292969213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1476143210583254710514950537740287 rfl
  have hInt84 : (215037452599519110331734292969213 : Int) * 1099511627776 ≤ (158401316457 : Int) * 1492640243332205683604266680320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16497032748950973089316142579712 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P01AtanValue.hi))) = N3.frac (158401316457) 1099511627776 := root129_rup_cert (158401316457 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082P01.g.lo = N3.frac (158401316453) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (158401316453 : Int) * 1099511627776 = (158401316453 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P01AtanValue.lo))) = q11EdgeS004G006082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082P01.g.hi = N3.frac (158401316457) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (158401316457 : Int) * 1099511627776 = (158401316457 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P01AtanValue.hi))) = q11EdgeS004G006082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082P01.l.lo = N3.frac (1446599837041) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1446599837041 : Int) * 2199023255552 = (1446599837041 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.lo) = q11EdgeS004G006082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082P01.l.hi = N3.frac (1446599837043) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1446599837043 : Int) * 2199023255552 = (1446599837043 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P01LogValue.hi) = q11EdgeS004G006082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082P01.a.lo = N3.frac (5345876959) (4294967296) := rfl
  have hInt107 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5345876959 : Int) * 4294967296 = (5345876959 : Int) * 4294967296 := rfl
  have hBridge110 : q11EdgeS004G006082P01AtanValue.lo = q11EdgeS004G006082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082P01.a.hi = N3.frac (684272250753) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (684272250753 : Int) * 549755813888 = (684272250753 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G006082P01AtanValue.hi = q11EdgeS004G006082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082P01_exact : edge (q11EdgeS004G006082X - pinnedEdge 1) q11EdgeS004G006082Y = q11EdgeS004G006082P01 := by
  rw [q11EdgeS004G006082P01U_exact]
  exact q11EdgeS004G006082P01AtU_exact

end Li2Lean.P0.Q11Data
end
