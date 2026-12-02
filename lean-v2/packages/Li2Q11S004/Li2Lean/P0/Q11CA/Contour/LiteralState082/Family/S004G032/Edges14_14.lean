/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G032.Coordinates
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
def q11EdgeS004G032082E0U : Rat := ((738189760394549504569 : Rat) / 404445669809923405000)
def q11EdgeS004G032082E0LogArgument : Rat := ((695602962054555948377643588435643351875761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082E0AtanArgument : Rat := ((738189760394549504569 : Rat) / 388173723612500000000)
theorem q11EdgeS004G032082E0U_exact : q11EdgeS004G032082X = q11EdgeS004G032082E0U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082E0U = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (738189760394549504569 : Int) * 404445669809923405000 = (738189760394549504569 : Int) * 404445669809923405000 := rfl
  have hBridge6 : q11EdgeS004G032082X = q11EdgeS004G032082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G032082E0LogArgument_exact : q11EdgeS004G032082E0U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082E0LogArgument := by
  have hBridge1 : q11EdgeS004G032082E0U = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (738189760394549504569 : Int) * (738189760394549504569 : Int) * (163576299827997588403941811966794025000000 : Int) = (544924122351362408327487338435643351875761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082E0U * q11EdgeS004G032082E0U) = N3.frac (544924122351362408327487338435643351875761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0U ^ 2) = (q11EdgeS004G032082E0U * q11EdgeS004G032082E0U) := pow_two q11EdgeS004G032082E0U
  have hBridge8 : (q11EdgeS004G032082E0U ^ 2) = N3.frac (544924122351362408327487338435643351875761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt10 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77634744722500000 : Int) * (77634744722500000 : Int) * (6543051993119903536157672478671761 : Int) = (6027153588127741602006250000000000 : Int) * 80889133961984681 * 80889133961984681 := rfl
  have hBridge14 : (q11EdgeS004G032082Y * q11EdgeS004G032082Y) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G032082Y ^ 2) = (q11EdgeS004G032082Y * q11EdgeS004G032082Y) := pow_two q11EdgeS004G032082Y
  have hBridge16 : (q11EdgeS004G032082Y ^ 2) = N3.frac (6027153588127741602006250000000000) (6543051993119903536157672478671761) := hBridge15.trans hBridge14
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6543051993119903536157672478671761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((544924122351362408327487338435643351875761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (695602962054555948377643588435643351875761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082E0U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (695602962054555948377643588435643351875761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082E0LogArgument = N3.frac (695602962054555948377643588435643351875761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (695602962054555948377643588435643351875761 : Int) * 163576299827997588403941811966794025000000 = (695602962054555948377643588435643351875761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082E0U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082E0AtanArgument_exact : q11EdgeS004G032082E0U / q11EdgeS004G032082Y = q11EdgeS004G032082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G032082E0U = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (738189760394549504569 : Int) * 80889133961984681 * (388173723612500000000 : Int) = (738189760394549504569 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082E0U / q11EdgeS004G032082Y) = N3.frac (738189760394549504569) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082E0AtanArgument = N3.frac (738189760394549504569) (388173723612500000000) := rfl
  have hInt10 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (738189760394549504569 : Int) * 388173723612500000000 = (738189760394549504569 : Int) * 388173723612500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082E0U / q11EdgeS004G032082Y) = q11EdgeS004G032082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082E0LogK : Int := 2
def q11EdgeS004G032082E0LogDown : Rat := ((292227368015 : Rat) / 274877906944)
def q11EdgeS004G032082E0LogUp : Rat := ((1168909472061 : Rat) / 1099511627776)
def q11EdgeS004G032082E0LogY : Rat := ((17349461071 : Rat) / 567105274959)
theorem q11EdgeS004G032082E0LogK_exact : logRed q11EdgeS004G032082E0LogArgument = q11EdgeS004G032082E0LogK := by
  have hBridge1 : q11EdgeS004G032082E0LogArgument = N3.frac (695602962054555948377643588435643351875761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30114108224001046823406059249421815114159 : Int) * 695602962054555948377643588435643351875761 + (128059278161158407826433249180889075890120 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082E0LogArgument.num = (695602962054555948377643588435643351875761 : Int) ∧ q11EdgeS004G032082E0LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (-30114108224001046823406059249421815114159) (128059278161158407826433249180889075890120) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 695602962054555948377643588435643351875761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (695602962054555948377643588435643351875761 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 695602962054555948377643588435643351875761 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 163576299827997588403941811966794025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (163576299827997588403941811966794025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 163576299827997588403941811966794025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (654305199311990353615767247867176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (695602962054555948377643588435643351875761 : Int) * 1 * (654305199311990353615767247867176100000000 : Int) = (695602962054555948377643588435643351875761 : Int) * 163576299827997588403941811966794025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082E0LogArgument / pow2z (2 : Int)) = N3.frac (695602962054555948377643588435643351875761) (654305199311990353615767247867176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (654305199311990353615767247867176100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654305199311990353615767247867176099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (695602962054555948377643588435643351875761 : Int) * 3 ≤ (4 : Int) * 654305199311990353615767247867176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 530411911084293569330138226161774344372717 rfl
  have hBridge42 : (q11EdgeS004G032082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (654305199311990353615767247867176100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654305199311990353615767247867176099999999 rfl
  have hInt45 : (2 : Int) * 654305199311990353615767247867176100000000 ≤ (695602962054555948377643588435643351875761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778198487539687137901396269572577855627283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G032082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 695602962054555948377643588435643351875761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G032082E0LogDown_exact : rdn (q11EdgeS004G032082E0LogArgument / pow2z q11EdgeS004G032082E0LogK) = q11EdgeS004G032082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G032082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G032082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E0LogArgument = N3.frac (695602962054555948377643588435643351875761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (654305199311990353615767247867176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (695602962054555948377643588435643351875761 : Int) * 1 * (654305199311990353615767247867176100000000 : Int) = (695602962054555948377643588435643351875761 : Int) * 163576299827997588403941811966794025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E0LogArgument / pow2z q11EdgeS004G032082E0LogK) = N3.frac (695602962054555948377643588435643351875761) (654305199311990353615767247867176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (654305199311990353615767247867176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1168909472060 : Int) * 654305199311990353615767247867176100000000 ≤ (695602962054555948377643588435643351875761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 520252644747122491784055184660954028737536 rfl
  have hInt18 : (695602962054555948377643588435643351875761 : Int) * 1099511627776 < ((1168909472060 : Int)+1) * 654305199311990353615767247867176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134052554564867861831712063206222071262463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082E0LogArgument / pow2z q11EdgeS004G032082E0LogK)) = N3.frac (1168909472060) 1099511627776 := root129_rdn_cert (1168909472060 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082E0LogDown = N3.frac (292227368015) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1168909472060 : Int) * 274877906944 = (292227368015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082E0LogArgument / pow2z q11EdgeS004G032082E0LogK)) = q11EdgeS004G032082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082E0LogUp_exact : rup (q11EdgeS004G032082E0LogArgument / pow2z q11EdgeS004G032082E0LogK) = q11EdgeS004G032082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G032082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G032082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E0LogArgument = N3.frac (695602962054555948377643588435643351875761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (654305199311990353615767247867176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (695602962054555948377643588435643351875761 : Int) * 1 * (654305199311990353615767247867176100000000 : Int) = (695602962054555948377643588435643351875761 : Int) * 163576299827997588403941811966794025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E0LogArgument / pow2z q11EdgeS004G032082E0LogK) = N3.frac (695602962054555948377643588435643351875761) (654305199311990353615767247867176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (654305199311990353615767247867176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1168909472061 : Int)-1) * 654305199311990353615767247867176100000000 < (695602962054555948377643588435643351875761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520252644747122491784055184660954028737535 rfl
  have hInt18 : (695602962054555948377643588435643351875761 : Int) * 1099511627776 ≤ (1168909472061 : Int) * 654305199311990353615767247867176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134052554564867861831712063206222071262464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082E0LogArgument / pow2z q11EdgeS004G032082E0LogK)) = N3.frac (1168909472061) 1099511627776 := root129_rup_cert (1168909472061 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082E0LogUp = N3.frac (1168909472061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1168909472061 : Int) * 1099511627776 = (1168909472061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082E0LogArgument / pow2z q11EdgeS004G032082E0LogK)) = q11EdgeS004G032082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082E0LogY_exact : logCoordinate q11EdgeS004G032082E0LogDown = q11EdgeS004G032082E0LogY := by
  have hBridge1 : q11EdgeS004G032082E0LogDown = N3.frac (292227368015) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((292227368015 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (17349461071 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082E0LogDown - (1 : Rat)) = N3.frac (17349461071) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((292227368015 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (567105274959 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082E0LogDown + (1 : Rat)) = N3.frac (567105274959) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17349461071 : Int) * 274877906944 * (567105274959 : Int) = (17349461071 : Int) * 274877906944 * (567105274959 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082E0LogDown - (1 : Rat)) / (q11EdgeS004G032082E0LogDown + (1 : Rat))) = N3.frac (17349461071) (567105274959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082E0LogDown = ((q11EdgeS004G032082E0LogDown - (1 : Rat)) / (q11EdgeS004G032082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082E0LogDown = N3.frac (17349461071) (567105274959) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt23 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17349461071 : Int) * 567105274959 = (17349461071 : Int) * 567105274959 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082E0LogDown = q11EdgeS004G032082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082E0LogH0 : Rat := ((147228075207013118529795741076439631324435351178564424468407141248049740288048822474385784185546439606573669242038941228 : Rat) / 147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265)
def q11EdgeS004G032082E0LogH1 : Rat := ((152633701911654883441079461021077618148493442989343577561835305770435235823958700314024875312243 : Rat) / 457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065)
def q11EdgeS004G032082E0LogH2 : Rat := ((284787411099682828315407686241673494268700756813784640882888587639203168 : Rat) / 1422985063758557421662529641263897869597863685323194370831903537658875865)
def q11EdgeS004G032082E0LogH3 : Rat := ((126508933320191963695872196690484197004949031039 : Rat) / 884917866096567633035645898611700696393357653733)
def q11EdgeS004G032082E0LogH4 : Rat := ((43708658715365928607060 : Rat) / 393076924638839212996499)
def q11EdgeS004G032082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082E0LogP1 : Rat := ((301003799454144467041 : Rat) / 321608392886322992451681)
def q11EdgeS004G032082E0LogP2 : Rat := ((90603287285830820954589774461953935295681 : Rat) / 103431958374923489575594975162406574903119725761)
def q11EdgeS004G032082E0LogP3 : Rat := ((27271933716070457595206578212914983472812631768468646494149921 : Rat) / 33264585906044199467435757847727482665924086150412335941525017763454241)
def q11EdgeS004G032082E0LogP4 : Rat := ((8208955666998792890487880813258122868140372769800966974870936267354227996897253761 : Rat) / 10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121)
def q11EdgeS004G032082E0LogP5 : Rat := ((2470926845317267384803406557490863061325668125701947443626018477609705696676497355536942349925877791201 : Rat) / 3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401)
def q11EdgeS004G032082E0LogP6 : Rat := ((743758368613740598388530084972296622860728613262354972109922212806048408006445363256082828692647157455059667938076424306241 : Rat) / 1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081)
theorem q11EdgeS004G032082E0LogH6_exact : hsum (q11EdgeS004G032082E0LogY ^ 2) 6 0 = q11EdgeS004G032082E0LogH6 := by
  have hBridge1 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt2 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge6 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge8 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082E0LogH5_exact : hsum (q11EdgeS004G032082E0LogY ^ 2) 5 1 = q11EdgeS004G032082E0LogH5 := by
  have hBridge1 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt2 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge6 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge8 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301003799454144467041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 321608392886322992451681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH6)) = q11EdgeS004G032082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 5 0 q11EdgeS004G032082E0LogH6 q11EdgeS004G032082E0LogH5 q11EdgeS004G032082E0LogH6_exact hBridge32
theorem q11EdgeS004G032082E0LogH4_exact : hsum (q11EdgeS004G032082E0LogY ^ 2) 4 2 = q11EdgeS004G032082E0LogH4 := by
  have hBridge1 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt2 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge6 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge8 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E0LogH4 = N3.frac (43708658715365928607060) (393076924638839212996499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3537692321749552916968491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301003799454144467041 : Int) * (1 : Int) * (3537692321749552916968491 : Int) = (301003799454144467041 : Int) * 321608392886322992451681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH5) = N3.frac (301003799454144467041) (3537692321749552916968491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3537692321749552916968491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (393076924638839212996499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3537692321749552916968491 + (301003799454144467041 : Int) * 9) * (393076924638839212996499 : Int) = (43708658715365928607060 : Int) * 9 * 3537692321749552916968491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH5)) = N3.frac (43708658715365928607060) (393076924638839212996499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (393076924638839212996499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (393076924638839212996499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43708658715365928607060 : Int) * 393076924638839212996499 = (43708658715365928607060 : Int) * 393076924638839212996499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH5)) = q11EdgeS004G032082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 4 1 q11EdgeS004G032082E0LogH5 q11EdgeS004G032082E0LogH4 q11EdgeS004G032082E0LogH5_exact hBridge32
theorem q11EdgeS004G032082E0LogH3_exact : hsum (q11EdgeS004G032082E0LogY ^ 2) 3 3 = q11EdgeS004G032082E0LogH3 := by
  have hBridge1 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt2 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge6 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge8 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E0LogH3 = N3.frac (126508933320191963695872196690484197004949031039) (884917866096567633035645898611700696393357653733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E0LogH4 = N3.frac (43708658715365928607060) (393076924638839212996499) := rfl
  have hInt19 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (393076924638839212996499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126416838013795376147949414087385813770479664819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301003799454144467041 : Int) * (43708658715365928607060 : Int) * (126416838013795376147949414087385813770479664819 : Int) = (13156472342369649703254657585483319209909460 : Int) * 321608392886322992451681 * 393076924638839212996499 := rfl
  have hBridge23 : ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH4) = N3.frac (13156472342369649703254657585483319209909460) (126416838013795376147949414087385813770479664819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126416838013795376147949414087385813770479664819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (884917866096567633035645898611700696393357653733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126416838013795376147949414087385813770479664819 + (13156472342369649703254657585483319209909460 : Int) * 7) * (884917866096567633035645898611700696393357653733 : Int) = (126508933320191963695872196690484197004949031039 : Int) * 7 * 126416838013795376147949414087385813770479664819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH4)) = N3.frac (126508933320191963695872196690484197004949031039) (884917866096567633035645898611700696393357653733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (884917866096567633035645898611700696393357653733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (884917866096567633035645898611700696393357653733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126508933320191963695872196690484197004949031039 : Int) * 884917866096567633035645898611700696393357653733 = (126508933320191963695872196690484197004949031039 : Int) * 884917866096567633035645898611700696393357653733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH4)) = q11EdgeS004G032082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 3 2 q11EdgeS004G032082E0LogH4 q11EdgeS004G032082E0LogH3 q11EdgeS004G032082E0LogH4_exact hBridge32
theorem q11EdgeS004G032082E0LogH2_exact : hsum (q11EdgeS004G032082E0LogY ^ 2) 2 4 = q11EdgeS004G032082E0LogH2 := by
  have hBridge1 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt2 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge6 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge8 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E0LogH2 = N3.frac (284787411099682828315407686241673494268700756813784640882888587639203168) (1422985063758557421662529641263897869597863685323194370831903537658875865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E0LogH3 = N3.frac (126508933320191963695872196690484197004949031039) (884917866096567633035645898611700696393357653733) := rfl
  have hInt19 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (884917866096567633035645898611700696393357653733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (284597012751711484332505928252779573919572737064638874166380707531775173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301003799454144467041 : Int) * (126508933320191963695872196690484197004949031039 : Int) * (284597012751711484332505928252779573919572737064638874166380707531775173 : Int) = (38079669594268796580351597778784069825603949829153343301576021485599 : Int) * 321608392886322992451681 * 884917866096567633035645898611700696393357653733 := rfl
  have hBridge23 : ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH3) = N3.frac (38079669594268796580351597778784069825603949829153343301576021485599) (284597012751711484332505928252779573919572737064638874166380707531775173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (284597012751711484332505928252779573919572737064638874166380707531775173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1422985063758557421662529641263897869597863685323194370831903537658875865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 284597012751711484332505928252779573919572737064638874166380707531775173 + (38079669594268796580351597778784069825603949829153343301576021485599 : Int) * 5) * (1422985063758557421662529641263897869597863685323194370831903537658875865 : Int) = (284787411099682828315407686241673494268700756813784640882888587639203168 : Int) * 5 * 284597012751711484332505928252779573919572737064638874166380707531775173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH3)) = N3.frac (284787411099682828315407686241673494268700756813784640882888587639203168) (1422985063758557421662529641263897869597863685323194370831903537658875865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1422985063758557421662529641263897869597863685323194370831903537658875865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1422985063758557421662529641263897869597863685323194370831903537658875865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284787411099682828315407686241673494268700756813784640882888587639203168 : Int) * 1422985063758557421662529641263897869597863685323194370831903537658875865 = (284787411099682828315407686241673494268700756813784640882888587639203168 : Int) * 1422985063758557421662529641263897869597863685323194370831903537658875865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH3)) = q11EdgeS004G032082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 2 3 q11EdgeS004G032082E0LogH3 q11EdgeS004G032082E0LogH2 q11EdgeS004G032082E0LogH3_exact hBridge32
theorem q11EdgeS004G032082E0LogH1_exact : hsum (q11EdgeS004G032082E0LogY ^ 2) 1 5 = q11EdgeS004G032082E0LogH1 := by
  have hBridge1 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt2 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge6 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge8 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E0LogH1 = N3.frac (152633701911654883441079461021077618148493442989343577561835305770435235823958700314024875312243) (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E0LogH2 = N3.frac (284787411099682828315407686241673494268700756813784640882888587639203168) (1422985063758557421662529641263897869597863685323194370831903537658875865) := rfl
  have hInt19 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1422985063758557421662529641263897869597863685323194370831903537658875865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301003799454144467041 : Int) * (284787411099682828315407686241673494268700756813784640882888587639203168 : Int) * (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 : Int) = (85722092777713926051854109581984081409343411973719585724309753989055612230822375129278785888 : Int) * 321608392886322992451681 * 1422985063758557421662529641263897869597863685323194370831903537658875865 := rfl
  have hBridge23 : ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH2) = N3.frac (85722092777713926051854109581984081409343411973719585724309753989055612230822375129278785888) (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 + (85722092777713926051854109581984081409343411973719585724309753989055612230822375129278785888 : Int) * 3) * (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 : Int) = (152633701911654883441079461021077618148493442989343577561835305770435235823958700314024875312243 : Int) * 3 * 457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH2)) = N3.frac (152633701911654883441079461021077618148493442989343577561835305770435235823958700314024875312243) (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152633701911654883441079461021077618148493442989343577561835305770435235823958700314024875312243 : Int) * 457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 = (152633701911654883441079461021077618148493442989343577561835305770435235823958700314024875312243 : Int) * 457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH2)) = q11EdgeS004G032082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 1 4 q11EdgeS004G032082E0LogH2 q11EdgeS004G032082E0LogH1 q11EdgeS004G032082E0LogH2_exact hBridge32
theorem q11EdgeS004G032082E0LogH0_exact : hsum (q11EdgeS004G032082E0LogY ^ 2) 0 6 = q11EdgeS004G032082E0LogH0 := by
  have hBridge1 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt2 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge6 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge8 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E0LogH0 = N3.frac (147228075207013118529795741076439631324435351178564424468407141248049740288048822474385784185546439606573669242038941228) (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E0LogH1 = N3.frac (152633701911654883441079461021077618148493442989343577561835305770435235823958700314024875312243) (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065) := rfl
  have hInt19 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (301003799454144467041 : Int) * (152633701911654883441079461021077618148493442989343577561835305770435235823958700314024875312243 : Int) * (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 : Int) = (45943324200159433499830480334890790087716701027923597225842141323483569027404046081502854902394320547452075697282963 : Int) * 321608392886322992451681 * 457643939456631508545082820734486902201252298732109573928332988049338540635183633816686789579065 := rfl
  have hBridge23 : ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH1) = N3.frac (45943324200159433499830480334890790087716701027923597225842141323483569027404046081502854902394320547452075697282963) (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 + (45943324200159433499830480334890790087716701027923597225842141323483569027404046081502854902394320547452075697282963 : Int) * 1) * (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 : Int) = (147228075207013118529795741076439631324435351178564424468407141248049740288048822474385784185546439606573669242038941228 : Int) * 1 * 147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH1)) = N3.frac (147228075207013118529795741076439631324435351178564424468407141248049740288048822474385784185546439606573669242038941228) (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147228075207013118529795741076439631324435351178564424468407141248049740288048822474385784185546439606573669242038941228 : Int) * 147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 = (147228075207013118529795741076439631324435351178564424468407141248049740288048822474385784185546439606573669242038941228 : Int) * 147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082E0LogY ^ 2) * q11EdgeS004G032082E0LogH1)) = q11EdgeS004G032082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 0 5 q11EdgeS004G032082E0LogH1 q11EdgeS004G032082E0LogH0 q11EdgeS004G032082E0LogH1_exact hBridge32
theorem q11EdgeS004G032082E0LogP0_exact : (q11EdgeS004G032082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082E0LogP0 := by
  have hBridge1 : q11EdgeS004G032082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082E0LogP1_exact : (q11EdgeS004G032082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082E0LogP1 := by
  have hBridge1 : q11EdgeS004G032082E0LogP1 = N3.frac (301003799454144467041) (321608392886322992451681) := rfl
  have hBridge2 : q11EdgeS004G032082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt4 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge8 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge10 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (301003799454144467041 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 1 * 321608392886322992451681 := rfl
  have hBridge15 : (q11EdgeS004G032082E0LogP0 * (q11EdgeS004G032082E0LogY ^ 2)) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (301003799454144467041 : Int) * 321608392886322992451681 = (301003799454144467041 : Int) * 321608392886322992451681 := rfl
  have hBridge19 : (q11EdgeS004G032082E0LogP0 * (q11EdgeS004G032082E0LogY ^ 2)) = q11EdgeS004G032082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 0 q11EdgeS004G032082E0LogP0 q11EdgeS004G032082E0LogP1 q11EdgeS004G032082E0LogP0_exact hBridge19
theorem q11EdgeS004G032082E0LogP2_exact : (q11EdgeS004G032082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082E0LogP2 := by
  have hBridge1 : q11EdgeS004G032082E0LogP2 = N3.frac (90603287285830820954589774461953935295681) (103431958374923489575594975162406574903119725761) := rfl
  have hBridge2 : q11EdgeS004G032082E0LogP1 = N3.frac (301003799454144467041) (321608392886322992451681) := rfl
  have hBridge3 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt4 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge8 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge10 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge9.trans hBridge8
  have hInt11 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (103431958374923489575594975162406574903119725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (301003799454144467041 : Int) * (301003799454144467041 : Int) * (103431958374923489575594975162406574903119725761 : Int) = (90603287285830820954589774461953935295681 : Int) * 321608392886322992451681 * 321608392886322992451681 := rfl
  have hBridge15 : (q11EdgeS004G032082E0LogP1 * (q11EdgeS004G032082E0LogY ^ 2)) = N3.frac (90603287285830820954589774461953935295681) (103431958374923489575594975162406574903119725761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (103431958374923489575594975162406574903119725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (103431958374923489575594975162406574903119725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90603287285830820954589774461953935295681 : Int) * 103431958374923489575594975162406574903119725761 = (90603287285830820954589774461953935295681 : Int) * 103431958374923489575594975162406574903119725761 := rfl
  have hBridge19 : (q11EdgeS004G032082E0LogP1 * (q11EdgeS004G032082E0LogY ^ 2)) = q11EdgeS004G032082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 1 q11EdgeS004G032082E0LogP1 q11EdgeS004G032082E0LogP2 q11EdgeS004G032082E0LogP1_exact hBridge19
theorem q11EdgeS004G032082E0LogP3_exact : (q11EdgeS004G032082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082E0LogP3 := by
  have hBridge1 : q11EdgeS004G032082E0LogP3 = N3.frac (27271933716070457595206578212914983472812631768468646494149921) (33264585906044199467435757847727482665924086150412335941525017763454241) := rfl
  have hBridge2 : q11EdgeS004G032082E0LogP2 = N3.frac (90603287285830820954589774461953935295681) (103431958374923489575594975162406574903119725761) := rfl
  have hBridge3 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt4 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge8 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge10 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge9.trans hBridge8
  have hInt11 : (103431958374923489575594975162406574903119725761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33264585906044199467435757847727482665924086150412335941525017763454241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90603287285830820954589774461953935295681 : Int) * (301003799454144467041 : Int) * (33264585906044199467435757847727482665924086150412335941525017763454241 : Int) = (27271933716070457595206578212914983472812631768468646494149921 : Int) * 103431958374923489575594975162406574903119725761 * 321608392886322992451681 := rfl
  have hBridge15 : (q11EdgeS004G032082E0LogP2 * (q11EdgeS004G032082E0LogY ^ 2)) = N3.frac (27271933716070457595206578212914983472812631768468646494149921) (33264585906044199467435757847727482665924086150412335941525017763454241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33264585906044199467435757847727482665924086150412335941525017763454241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33264585906044199467435757847727482665924086150412335941525017763454241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27271933716070457595206578212914983472812631768468646494149921 : Int) * 33264585906044199467435757847727482665924086150412335941525017763454241 = (27271933716070457595206578212914983472812631768468646494149921 : Int) * 33264585906044199467435757847727482665924086150412335941525017763454241 := rfl
  have hBridge19 : (q11EdgeS004G032082E0LogP2 * (q11EdgeS004G032082E0LogY ^ 2)) = q11EdgeS004G032082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 2 q11EdgeS004G032082E0LogP2 q11EdgeS004G032082E0LogP3 q11EdgeS004G032082E0LogP2_exact hBridge19
theorem q11EdgeS004G032082E0LogP4_exact : (q11EdgeS004G032082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082E0LogP4 := by
  have hBridge1 : q11EdgeS004G032082E0LogP4 = N3.frac (8208955666998792890487880813258122868140372769800966974870936267354227996897253761) (10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121) := rfl
  have hBridge2 : q11EdgeS004G032082E0LogP3 = N3.frac (27271933716070457595206578212914983472812631768468646494149921) (33264585906044199467435757847727482665924086150412335941525017763454241) := rfl
  have hBridge3 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt4 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge8 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge10 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge9.trans hBridge8
  have hInt11 : (33264585906044199467435757847727482665924086150412335941525017763454241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27271933716070457595206578212914983472812631768468646494149921 : Int) * (301003799454144467041 : Int) * (10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121 : Int) = (8208955666998792890487880813258122868140372769800966974870936267354227996897253761 : Int) * 33264585906044199467435757847727482665924086150412335941525017763454241 * 321608392886322992451681 := rfl
  have hBridge15 : (q11EdgeS004G032082E0LogP3 * (q11EdgeS004G032082E0LogY ^ 2)) = N3.frac (8208955666998792890487880813258122868140372769800966974870936267354227996897253761) (10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8208955666998792890487880813258122868140372769800966974870936267354227996897253761 : Int) * 10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121 = (8208955666998792890487880813258122868140372769800966974870936267354227996897253761 : Int) * 10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121 := rfl
  have hBridge19 : (q11EdgeS004G032082E0LogP3 * (q11EdgeS004G032082E0LogY ^ 2)) = q11EdgeS004G032082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 3 q11EdgeS004G032082E0LogP3 q11EdgeS004G032082E0LogP4 q11EdgeS004G032082E0LogP3_exact hBridge19
theorem q11EdgeS004G032082E0LogP5_exact : (q11EdgeS004G032082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082E0LogP5 := by
  have hBridge1 : q11EdgeS004G032082E0LogP5 = N3.frac (2470926845317267384803406557490863061325668125701947443626018477609705696676497355536942349925877791201) (3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401) := rfl
  have hBridge2 : q11EdgeS004G032082E0LogP4 = N3.frac (8208955666998792890487880813258122868140372769800966974870936267354227996897253761) (10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121) := rfl
  have hBridge3 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt4 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge8 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge10 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge9.trans hBridge8
  have hInt11 : (10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8208955666998792890487880813258122868140372769800966974870936267354227996897253761 : Int) * (301003799454144467041 : Int) * (3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401 : Int) = (2470926845317267384803406557490863061325668125701947443626018477609705696676497355536942349925877791201 : Int) * 10698170013271905394560377627559434077431871918412951078844147772581939910952344686623847029121 * 321608392886322992451681 := rfl
  have hBridge15 : (q11EdgeS004G032082E0LogP4 * (q11EdgeS004G032082E0LogY ^ 2)) = N3.frac (2470926845317267384803406557490863061325668125701947443626018477609705696676497355536942349925877791201) (3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2470926845317267384803406557490863061325668125701947443626018477609705696676497355536942349925877791201 : Int) * 3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401 = (2470926845317267384803406557490863061325668125701947443626018477609705696676497355536942349925877791201 : Int) * 3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401 := rfl
  have hBridge19 : (q11EdgeS004G032082E0LogP4 * (q11EdgeS004G032082E0LogY ^ 2)) = q11EdgeS004G032082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 4 q11EdgeS004G032082E0LogP4 q11EdgeS004G032082E0LogP5 q11EdgeS004G032082E0LogP4_exact hBridge19
theorem q11EdgeS004G032082E0LogP6_exact : (q11EdgeS004G032082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082E0LogP6 := by
  have hBridge1 : q11EdgeS004G032082E0LogP6 = N3.frac (743758368613740598388530084972296622860728613262354972109922212806048408006445363256082828692647157455059667938076424306241) (1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081) := rfl
  have hBridge2 : q11EdgeS004G032082E0LogP5 = N3.frac (2470926845317267384803406557490863061325668125701947443626018477609705696676497355536942349925877791201) (3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401) := rfl
  have hBridge3 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hInt4 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge8 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge10 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge9.trans hBridge8
  have hInt11 : (3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2470926845317267384803406557490863061325668125701947443626018477609705696676497355536942349925877791201 : Int) * (301003799454144467041 : Int) * (1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081 : Int) = (743758368613740598388530084972296622860728613262354972109922212806048408006445363256082828692647157455059667938076424306241 : Int) * 3440621264793030212640683624324526402101633013760593526858783615481912494730370820401918264872198461231781699992402401 * 321608392886322992451681 := rfl
  have hBridge15 : (q11EdgeS004G032082E0LogP5 * (q11EdgeS004G032082E0LogY ^ 2)) = N3.frac (743758368613740598388530084972296622860728613262354972109922212806048408006445363256082828692647157455059667938076424306241) (1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (743758368613740598388530084972296622860728613262354972109922212806048408006445363256082828692647157455059667938076424306241 : Int) * 1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081 = (743758368613740598388530084972296622860728613262354972109922212806048408006445363256082828692647157455059667938076424306241 : Int) * 1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081 := rfl
  have hBridge19 : (q11EdgeS004G032082E0LogP5 * (q11EdgeS004G032082E0LogY ^ 2)) = q11EdgeS004G032082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0LogY ^ 2) 5 q11EdgeS004G032082E0LogP5 q11EdgeS004G032082E0LogP6 q11EdgeS004G032082E0LogP5_exact hBridge19
def q11EdgeS004G032082E0LogPositive : QI := ⟨((1591542524463 : Rat) / 1099511627776), ((1591542524465 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082E0LogPositive_exact : logPos q11EdgeS004G032082E0LogArgument q11EdgeS004G032082E0LogK = q11EdgeS004G032082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082E0LogArgument q11EdgeS004G032082E0LogK q11EdgeS004G032082E0LogDown q11EdgeS004G032082E0LogUp q11EdgeS004G032082E0LogY q11EdgeS004G032082E0LogH0 q11EdgeS004G032082E0LogP6 q11EdgeS004G032082E0LogPositive
    q11EdgeS004G032082E0LogDown_exact q11EdgeS004G032082E0LogUp_exact q11EdgeS004G032082E0LogY_exact q11EdgeS004G032082E0LogH0_exact q11EdgeS004G032082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E0LogDown = N3.frac (292227368015) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G032082E0LogUp = N3.frac (1168909472061) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082E0LogY = N3.frac (17349461071) (567105274959) := rfl
  have hBridge7 : q11EdgeS004G032082E0LogH0 = N3.frac (147228075207013118529795741076439631324435351178564424468407141248049740288048822474385784185546439606573669242038941228) (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265) := rfl
  have hBridge8 : q11EdgeS004G032082E0LogP6 = N3.frac (743758368613740598388530084972296622860728613262354972109922212806048408006445363256082828692647157455059667938076424306241) (1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (292227368015 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292227368014 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (567105274959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567105274958 rfl
  have hInt15 : (0 : Int) * 567105274959 ≤ (17349461071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17349461071 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G032082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17349461071 : Int) * (147228075207013118529795741076439631324435351178564424468407141248049740288048822474385784185546439606573669242038941228 : Int) * (83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135 : Int) = (2554327759362334366118999963387285018944883296328717451980149566461437323799163372066746057362945394816902430208384687501242935188 : Int) * 567105274959 * 147182131882812959096295910596104740534347634477536500871181299106726256719021418428304281330644045286026217166341658265 := rfl
  have hBridge21 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0) = N3.frac (2554327759362334366118999963387285018944883296328717451980149566461437323799163372066746057362945394816902430208384687501242935188) (83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2554327759362334366118999963387285018944883296328717451980149566461437323799163372066746057362945394816902430208384687501242935188 : Int) * (83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135 : Int) = (5108655518724668732237999926774570037889766592657434903960299132922874647598326744133492114725890789633804860416769375002485870376 : Int) * 1 * 83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0)) = N3.frac (5108655518724668732237999926774570037889766592657434903960299132922874647598326744133492114725890789633804860416769375002485870376) (83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (627520517190882507230440595313311776106939705553684610997063804922832431965657823713591264959391472009893062633798224761180066274523988060709253040945679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17349461071 : Int) * (743758368613740598388530084972296622860728613262354972109922212806048408006445363256082828692647157455059667938076424306241 : Int) * (627520517190882507230440595313311776106939705553684610997063804922832431965657823713591264959391472009893062633798224761180066274523988060709253040945679 : Int) = (12903806862494560747434048042139182371786979730491041898404386163916714528049348546899862840354643682205365140873843762124006411844111 : Int) * 567105274959 * 1106532675500594394799034386516810632653926453941899227808596337360792282874551479549273943221409294212561933402071183398294055356572100886081 := rfl
  have hBridge31 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) = N3.frac (12903806862494560747434048042139182371786979730491041898404386163916714528049348546899862840354643682205365140873843762124006411844111) (627520517190882507230440595313311776106939705553684610997063804922832431965657823713591264959391472009893062633798224761180066274523988060709253040945679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (567105274959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17349461071 : Int) * (17349461071 : Int) * (321608392886322992451681 : Int) = (301003799454144467041 : Int) * 567105274959 * 567105274959 := rfl
  have hBridge36 : (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) = N3.frac (301003799454144467041) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G032082E0LogY ^ 2) = (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogY) := pow_two q11EdgeS004G032082E0LogY
  have hBridge38 : (q11EdgeS004G032082E0LogY ^ 2) = N3.frac (301003799454144467041) (321608392886322992451681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 321608392886322992451681 - (301003799454144467041 : Int) * 1) * (321608392886322992451681 : Int) = (321307389086868847984640 : Int) * 1 * 321608392886322992451681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2)) = N3.frac (321307389086868847984640) (321608392886322992451681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (627520517190882507230440595313311776106939705553684610997063804922832431965657823713591264959391472009893062633798224761180066274523988060709253040945679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (321608392886322992451681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (626933200242420127248772743589614979754216477354972296057277336328748566755372867790332299768851152852489988998993077965974517511228082512523754744053760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (321307389086868847984640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12903806862494560747434048042139182371786979730491041898404386163916714528049348546899862840354643682205365140873843762124006411844111 : Int) * 321608392886322992451681 * (626933200242420127248772743589614979754216477354972296057277336328748566755372867790332299768851152852489988998993077965974517511228082512523754744053760 : Int) = (12903806862494560747434048042139182371786979730491041898404386163916714528049348546899862840354643682205365140873843762124006411844111 : Int) * 627520517190882507230440595313311776106939705553684610997063804922832431965657823713591264959391472009893062633798224761180066274523988060709253040945679 * (321307389086868847984640 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2))) = N3.frac (12903806862494560747434048042139182371786979730491041898404386163916714528049348546899862840354643682205365140873843762124006411844111) (626933200242420127248772743589614979754216477354972296057277336328748566755372867790332299768851152852489988998993077965974517511228082512523754744053760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (626933200242420127248772743589614979754216477354972296057277336328748566755372867790332299768851152852489988998993077965974517511228082512523754744053760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (313466600121210063624386371794807489877108238677486148028638668164374283377686433895166149884425576426244994499496538982987258755614041256261877372026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12903806862494560747434048042139182371786979730491041898404386163916714528049348546899862840354643682205365140873843762124006411844111 : Int) * (313466600121210063624386371794807489877108238677486148028638668164374283377686433895166149884425576426244994499496538982987258755614041256261877372026880 : Int) = (12903806862494560747434048042139182371786979730491041898404386163916714528049348546899862840354643682205365140873843762124006411844111 : Int) * 1 * 626933200242420127248772743589614979754216477354972296057277336328748566755372867790332299768851152852489988998993077965974517511228082512523754744053760 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2)))) = N3.frac (12903806862494560747434048042139182371786979730491041898404386163916714528049348546899862840354643682205365140873843762124006411844111) (313466600121210063624386371794807489877108238677486148028638668164374283377686433895166149884425576426244994499496538982987258755614041256261877372026880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G032082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G032082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G032082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G032082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1168909472061 : Int) * 274877906944 - (292227368015 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G032082E0LogUp - q11EdgeS004G032082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1168909472060 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (292227368015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1168909472060 : Int) = (1 : Int) * 1099511627776 * (292227368015 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G032082E0LogUp - q11EdgeS004G032082E0LogDown) / q11EdgeS004G032082E0LogDown) = N3.frac (1) (1168909472060) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (313466600121210063624386371794807489877108238677486148028638668164374283377686433895166149884425576426244994499496538982987258755614041256261877372026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5108655518724668732237999926774570037889766592657434903960299132922874647598326744133492114725890789633804860416769375002485870376 : Int) * 313466600121210063624386371794807489877108238677486148028638668164374283377686433895166149884425576426244994499496538982987258755614041256261877372026880 - (12903806862494560747434048042139182371786979730491041898404386163916714528049348546899862840354643682205365140873843762124006411844111 : Int) * 83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135) * (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 : Int) = (134300353619916567720272043109255129748600463227385447359854719990516777003307756594126871732219942514867857577591841181351246260868951649115776707193239 : Int) * 83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135 * 313466600121210063624386371794807489877108238677486148028638668164374283377686433895166149884425576426244994499496538982987258755614041256261877372026880 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2))))) = N3.frac (134300353619916567720272043109255129748600463227385447359854719990516777003307756594126871732219942514867857577591841181351246260868951649115776707193239) (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G032082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((134300353619916567720272043109255129748600463227385447359854719990516777003307756594126871732219942514867857577591841181351246260868951649115776707193239 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160) * (209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000 : Int) = (302905961480342530662449993686470604053970996445553430695719833515604757456615997887175207813313151389910172947502713045630606805414117927741157315550201604922316550119 : Int) * 2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2))))) + ((q11EdgeS004G032082E0LogK : Rat) * L2.lo)) = N3.frac (302905961480342530662449993686470604053970996445553430695719833515604757456615997887175207813313151389910172947502713045630606805414117927741157315550201604922316550119) (209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (313466600121210063624386371794807489877108238677486148028638668164374283377686433895166149884425576426244994499496538982987258755614041256261877372026880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5108655518724668732237999926774570037889766592657434903960299132922874647598326744133492114725890789633804860416769375002485870376 : Int) * 313466600121210063624386371794807489877108238677486148028638668164374283377686433895166149884425576426244994499496538982987258755614041256261877372026880 + (12903806862494560747434048042139182371786979730491041898404386163916714528049348546899862840354643682205365140873843762124006411844111 : Int) * 83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135) * (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 : Int) = (134300353619916567900925339184178980212677135817334000564872436217391363580969162888960875124910822171465937342556852732226358233102764318851866473010793 : Int) * 83467763370454443534673312537031260475094567834074565635510013669058814902985462703193689092131781694487945686600831950508839886135 * 313466600121210063624386371794807489877108238677486148028638668164374283377686433895166149884425576426244994499496538982987258755614041256261877372026880 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2))))) = N3.frac (134300353619916567900925339184178980212677135817334000564872436217391363580969162888960875124910822171465937342556852732226358233102764318851866473010793) (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1168909472060 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((134300353619916567900925339184178980212677135817334000564872436217391363580969162888960875124910822171465937342556852732226358233102764318851866473010793 : Int) * 1168909472060 + (1 : Int) * 2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160) * (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 : Int) = (134300353621793758781226323683817499296031215511316079006874725278900767906730376092730800812569179608346624702382502019040364660858078483697627461850729 : Int) * 2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 * 1168909472060 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2))))) + ((q11EdgeS004G032082E0LogUp - q11EdgeS004G032082E0LogDown) / q11EdgeS004G032082E0LogDown)) = N3.frac (134300353621793758781226323683817499296031215511316079006874725278900767906730376092730800812569179608346624702382502019040364660858078483697627461850729) (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G032082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((134300353621793758781226323683817499296031215511316079006874725278900767906730376092730800812569179608346624702382502019040364660858078483697627461850729 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160) * (209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000 : Int) = (302905961480521553553050466420565158043207080571936061664319107257314351894770558057625911343399368046405371504705301976490797037021753271325568209680535178987302424601 : Int) * 2194266200848470445370704602563652429139757670742403036200470677150619983643805037266163049190979034983714961496475772880910811289298288793833141604188160 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2))))) + ((q11EdgeS004G032082E0LogUp - q11EdgeS004G032082E0LogDown) / q11EdgeS004G032082E0LogDown)) + ((q11EdgeS004G032082E0LogK : Rat) * L2.hi)) = N3.frac (302905961480521553553050466420565158043207080571936061664319107257314351894770558057625911343399368046405371504705301976490797037021753271325568209680535178987302424601) (209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1591542524463 : Int) * 209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000 ≤ (302905961480342530662449993686470604053970996445553430695719833515604757456615997887175207813313151389910172947502713045630606805414117927741157315550201604922316550119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75396640284154624529266191165258316124407819185845525220225814057734554429282454275294735590606012458550213449006370406574345320657876576872901465103924050086376505344 rfl
  have hInt114 : (302905961480342530662449993686470604053970996445553430695719833515604757456615997887175207813313151389910172947502713045630606805414117927741157315550201604922316550119 : Int) * 1099511627776 < ((1591542524463 : Int)+1) * 209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133864891626595807043715128506720866036900247253058572928165020478877001017705178215451099636499989870676753551618836815497379693961787500297770150896075949913623494655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2))))) + ((q11EdgeS004G032082E0LogK : Rat) * L2.lo))) = N3.frac (1591542524463) 1099511627776 := root129_rdn_cert (1591542524463 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1591542524465 : Int)-1) * 209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000 < (302905961480521553553050466420565158043207080571936061664319107257314351894770558057625911343399368046405371504705301976490797037021753271325568209680535178987302424601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62972858226694738895693141694960374518141235645036441470365345293239613471883875714034365967940018887468450819868444616428202280762873162972901767160400108237017317375 rfl
  have hInt118 : (302905961480521553553050466420565158043207080571936061664319107257314351894770558057625911343399368046405371504705301976490797037021753271325568209680535178987302424601 : Int) * 1099511627776 ≤ (1591542524465 : Int) * 209261531910750431572981319671979182161308066438904098148390834536611555446987632490745835227106002329226967000625207222071725014619664077170671616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146288673684055692677288177977018807643166830793867656678025489243371941975103756776711469259165983441758516180756762605643522733856790914197769848839599891762982682624 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2))))) + ((q11EdgeS004G032082E0LogUp - q11EdgeS004G032082E0LogDown) / q11EdgeS004G032082E0LogDown)) + ((q11EdgeS004G032082E0LogK : Rat) * L2.hi))) = N3.frac (1591542524465) 1099511627776 := root129_rup_cert (1591542524465 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G032082E0LogPositive.lo = N3.frac (1591542524463) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G032082E0LogPositive.hi = N3.frac (1591542524465) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1591542524463 : Int) * 1099511627776 = (1591542524463 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2))))) + ((q11EdgeS004G032082E0LogK : Rat) * L2.lo))) = q11EdgeS004G032082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1591542524465 : Int) * 1099511627776 = (1591542524465 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G032082E0LogY * q11EdgeS004G032082E0LogP6) / ((1 : Rat) - (q11EdgeS004G032082E0LogY ^ 2))))) + ((q11EdgeS004G032082E0LogUp - q11EdgeS004G032082E0LogDown) / q11EdgeS004G032082E0LogDown)) + ((q11EdgeS004G032082E0LogK : Rat) * L2.hi))) = q11EdgeS004G032082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G032082E0LogValue : QI := ⟨((1591542524463 : Rat) / 1099511627776), ((1591542524465 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082E0LogValue_exact : logI q11EdgeS004G032082E0LogArgument = q11EdgeS004G032082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082E0LogArgument q11EdgeS004G032082E0LogK q11EdgeS004G032082E0LogPositive q11EdgeS004G032082E0LogValue q11EdgeS004G032082E0LogK_exact q11EdgeS004G032082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E0LogArgument = N3.frac (695602962054555948377643588435643351875761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (695602962054555948377643588435643351875761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 695602962054555948377643588435643351875760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082E0LogPositive.lo = N3.frac (1591542524463) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G032082E0LogPositive.hi = N3.frac (1591542524465) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082E0LogValue.lo = N3.frac (1591542524463) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G032082E0LogValue.hi = N3.frac (1591542524465) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1591542524463 : Int) * 1099511627776 = (1591542524463 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G032082E0LogPositive.lo = q11EdgeS004G032082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591542524465 : Int) * 1099511627776 = (1591542524465 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082E0LogPositive.hi = q11EdgeS004G032082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082E0AtanMagnitude : Rat := ((738189760394549504569 : Rat) / 388173723612500000000)
def q11EdgeS004G032082E0AtanReduced : Rat := ((388173723612500000000 : Rat) / 738189760394549504569)
def q11EdgeS004G032082E0AtanRatio : Rat := ((38157686830450495431 : Rat) / 1864553244401599009138)
def q11EdgeS004G032082E0AtanDown : Rat := ((22501272347 : Rat) / 1099511627776)
def q11EdgeS004G032082E0AtanUp : Rat := ((5625318087 : Rat) / 274877906944)
def q11EdgeS004G032082E0AtanIndex : Nat := 2
theorem q11EdgeS004G032082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082E0AtanArgument = q11EdgeS004G032082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082E0AtanArgument = N3.frac (738189760394549504569) (388173723612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (0 : Int) * 388173723612500000000 ≤ (738189760394549504569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 738189760394549504569 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082E0AtanMagnitude = N3.frac (738189760394549504569) (388173723612500000000) := rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (738189760394549504569 : Int) * 388173723612500000000 = (738189760394549504569 : Int) * 388173723612500000000 := rfl
  have hBridge11 : q11EdgeS004G032082E0AtanArgument = q11EdgeS004G032082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082E0AtanMagnitude = q11EdgeS004G032082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G032082E0AtanMagnitude = N3.frac (738189760394549504569) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (1 : Int) * 388173723612500000000 < (738189760394549504569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350016036782049504568 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (738189760394549504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (738189760394549504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 388173723612500000000 * (738189760394549504569 : Int) = (388173723612500000000 : Int) * 1 * (738189760394549504569 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082E0AtanMagnitude) = N3.frac (388173723612500000000) (738189760394549504569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082E0AtanReduced = N3.frac (388173723612500000000) (738189760394549504569) := rfl
  have hInt14 : (738189760394549504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (738189760394549504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (388173723612500000000 : Int) * 738189760394549504569 = (388173723612500000000 : Int) * 738189760394549504569 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082E0AtanMagnitude) = q11EdgeS004G032082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082E0AtanIndex_exact : atIdx q11EdgeS004G032082E0AtanReduced = q11EdgeS004G032082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G032082E0AtanReduced = N3.frac (388173723612500000000) (738189760394549504569) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (738189760394549504569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738189760394549504568 rfl
  have hInt12 : (1 : Int) * 738189760394549504569 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2367200028505450495431 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (738189760394549504569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738189760394549504568 rfl
  have hInt24 : (3 : Int) * 738189760394549504569 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 890820507716351486293 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (738189760394549504569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738189760394549504568 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (388173723612500000000 : Int) * 8 < (5 : Int) * 738189760394549504569 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585559013072747522844 rfl
  have hBridge37 : q11EdgeS004G032082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G032082E0AtanIndex]
theorem q11EdgeS004G032082E0AtanRatio_exact : (q11EdgeS004G032082E0AtanReduced - (q11EdgeS004G032082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082E0AtanReduced * ((q11EdgeS004G032082E0AtanIndex : Rat) / 4)) = q11EdgeS004G032082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G032082E0AtanReduced = N3.frac (388173723612500000000) (738189760394549504569) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G032082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G032082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (738189760394549504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1476379520789099009138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((388173723612500000000 : Int) * 2 - (1 : Int) * 738189760394549504569) * (1476379520789099009138 : Int) = (38157686830450495431 : Int) * 738189760394549504569 * 2 := rfl
  have hBridge16 : (q11EdgeS004G032082E0AtanReduced - ((q11EdgeS004G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (38157686830450495431) (1476379520789099009138) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (738189760394549504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (738189760394549504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388173723612500000000 : Int) * (1 : Int) * (738189760394549504569 : Int) = (194086861806250000000 : Int) * 738189760394549504569 * 2 := rfl
  have hBridge22 : (q11EdgeS004G032082E0AtanReduced * ((q11EdgeS004G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (194086861806250000000) (738189760394549504569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (738189760394549504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (738189760394549504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 738189760394549504569 + (194086861806250000000 : Int) * 1) * (738189760394549504569 : Int) = (932276622200799504569 : Int) * 1 * 738189760394549504569 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082E0AtanReduced * ((q11EdgeS004G032082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (932276622200799504569) (738189760394549504569) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1476379520789099009138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (738189760394549504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1864553244401599009138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (932276622200799504569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38157686830450495431 : Int) * 738189760394549504569 * (1864553244401599009138 : Int) = (38157686830450495431 : Int) * 1476379520789099009138 * (932276622200799504569 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082E0AtanReduced - ((q11EdgeS004G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082E0AtanReduced * ((q11EdgeS004G032082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38157686830450495431) (1864553244401599009138) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082E0AtanRatio = N3.frac (38157686830450495431) (1864553244401599009138) := rfl
  have hInt35 : (1864553244401599009138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1864553244401599009138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38157686830450495431 : Int) * 1864553244401599009138 = (38157686830450495431 : Int) * 1864553244401599009138 := rfl
  have hBridge38 : ((q11EdgeS004G032082E0AtanReduced - ((q11EdgeS004G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082E0AtanReduced * ((q11EdgeS004G032082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082E0AtanDown_exact : rdn q11EdgeS004G032082E0AtanRatio = q11EdgeS004G032082E0AtanDown := by
  have hBridge1 : q11EdgeS004G032082E0AtanRatio = N3.frac (38157686830450495431) (1864553244401599009138) := rfl
  have hInt2 : 0 < (1864553244401599009138 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22501272347 : Int) * 1864553244401599009138 ≤ (38157686830450495431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1352630007824980984570 rfl
  have hInt4 : (38157686830450495431 : Int) * 1099511627776 < ((22501272347 : Int)+1) * 1864553244401599009138 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511923236576618024567 rfl
  have hBridge5 : (rdn q11EdgeS004G032082E0AtanRatio) = N3.frac (22501272347) 1099511627776 := root129_rdn_cert (22501272347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22501272347 : Int) * 1099511627776 = (22501272347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082E0AtanRatio) = q11EdgeS004G032082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082E0AtanUp_exact : rup q11EdgeS004G032082E0AtanRatio = q11EdgeS004G032082E0AtanUp := by
  have hBridge1 : q11EdgeS004G032082E0AtanRatio = N3.frac (38157686830450495431) (1864553244401599009138) := rfl
  have hInt2 : 0 < (1864553244401599009138 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22501272348 : Int)-1) * 1864553244401599009138 < (38157686830450495431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1352630007824980984569 rfl
  have hInt4 : (38157686830450495431 : Int) * 1099511627776 ≤ (22501272348 : Int) * 1864553244401599009138 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511923236576618024568 rfl
  have hBridge5 : (rup q11EdgeS004G032082E0AtanRatio) = N3.frac (22501272348) 1099511627776 := root129_rup_cert (22501272348 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082E0AtanUp = N3.frac (5625318087) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22501272348 : Int) * 274877906944 = (5625318087 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082E0AtanRatio) = q11EdgeS004G032082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082E0AtanH0 : Rat := ((8946247048428020767907768525451346909499802883190798443060597980796405137185435267462963865230154440289858951201138521044573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G032082E0AtanH1 : Rat := ((2466445276609328488688256300337314733863099632676123862784715462773503212489415808077225848733881563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G032082E0AtanH2 : Rat := ((1224058850565496917976272290041397145645061013927086373268222693953894541613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G032082E0AtanH3 : Rat := ((144641547476096350615172584549437851221567266708559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G032082E0AtanH4 : Rat := ((13293627250445816119772255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G032082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082E0AtanP1 : Rat := ((506307257233866888409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G032082E0AtanP2 : Rat := ((256347038727681054601665489720107658551281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G032082E0AtanP3 : Rat := ((129790366078236049026340668267620545375710431372095708231001929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G032082E0AtanP4 : Rat := ((65713804264451210441226153539330166413382084367629516808706068787026303923706740961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G032082E0AtanP5 : Rat := ((33271375999537477897672253073042310677027839650322907936735598946168857115156855895046697214967256421049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G032082E0AtanP6 : Rat := ((16845539126722526881166277317530093694116571803230809697000543727943769455281450937986827233957790696773714694603355201721041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G032082E0AtanH6_exact : hsum (-q11EdgeS004G032082E0AtanDown ^ 2) 6 0 = q11EdgeS004G032082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge8 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (-506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082E0AtanH5_exact : hsum (-q11EdgeS004G032082E0AtanDown ^ 2) 5 1 = q11EdgeS004G032082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge8 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (-506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-506307257233866888409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH6)) = q11EdgeS004G032082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E0AtanDown ^ 2) 5 0 q11EdgeS004G032082E0AtanH6 q11EdgeS004G032082E0AtanH5 q11EdgeS004G032082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_254e53acbc8da6e3 : q11EdgeS004G032082E0AtanH4 = N3.frac (13293627250445816119772255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanH4_exact : hsum (-q11EdgeS004G032082E0AtanDown ^ 2) 4 2 = q11EdgeS004G032082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge8 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (-506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E0AtanH4 = N3.frac (13293627250445816119772255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_254e53acbc8da6e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-506307257233866888409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-506307257233866888409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH5) = N3.frac (-506307257233866888409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-506307257233866888409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293627250445816119772255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH5)) = N3.frac (13293627250445816119772255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293627250445816119772255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293627250445816119772255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH5)) = q11EdgeS004G032082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E0AtanDown ^ 2) 4 1 q11EdgeS004G032082E0AtanH5 q11EdgeS004G032082E0AtanH4 q11EdgeS004G032082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b972db7291c48b5a : q11EdgeS004G032082E0AtanH3 = N3.frac (144641547476096350615172584549437851221567266708559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanH3_exact : hsum (-q11EdgeS004G032082E0AtanDown ^ 2) 3 3 = q11EdgeS004G032082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge8 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (-506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E0AtanH3 = N3.frac (144641547476096350615172584549437851221567266708559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b972db7291c48b5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E0AtanH4 = N3.frac (13293627250445816119772255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_254e53acbc8da6e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-506307257233866888409 : Int) * (13293627250445816119772255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6730659951862612427459127067738246338579292295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH4) = N3.frac (-6730659951862612427459127067738246338579292295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6730659951862612427459127067738246338579292295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144641547476096350615172584549437851221567266708559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH4)) = N3.frac (144641547476096350615172584549437851221567266708559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144641547476096350615172584549437851221567266708559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144641547476096350615172584549437851221567266708559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH4)) = q11EdgeS004G032082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E0AtanDown ^ 2) 3 2 q11EdgeS004G032082E0AtanH4 q11EdgeS004G032082E0AtanH3 q11EdgeS004G032082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_46af947fe6995593 : q11EdgeS004G032082E0AtanH2 = N3.frac (1224058850565496917976272290041397145645061013927086373268222693953894541613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanH2_exact : hsum (-q11EdgeS004G032082E0AtanDown ^ 2) 2 4 = q11EdgeS004G032082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge8 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (-506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E0AtanH2 = N3.frac (1224058850565496917976272290041397145645061013927086373268222693953894541613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46af947fe6995593
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E0AtanH3 = N3.frac (144641547476096350615172584549437851221567266708559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b972db7291c48b5a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-506307257233866888409 : Int) * (144641547476096350615172584549437851221567266708559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-73233065184684484990575594689077164677065321543512942010080708378192631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH3) = N3.frac (-73233065184684484990575594689077164677065321543512942010080708378192631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-73233065184684484990575594689077164677065321543512942010080708378192631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224058850565496917976272290041397145645061013927086373268222693953894541613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH3)) = N3.frac (1224058850565496917976272290041397145645061013927086373268222693953894541613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224058850565496917976272290041397145645061013927086373268222693953894541613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224058850565496917976272290041397145645061013927086373268222693953894541613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH3)) = q11EdgeS004G032082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E0AtanDown ^ 2) 2 3 q11EdgeS004G032082E0AtanH3 q11EdgeS004G032082E0AtanH2 q11EdgeS004G032082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4ea21b742505960e : q11EdgeS004G032082E0AtanH1 = N3.frac (2466445276609328488688256300337314733863099632676123862784715462773503212489415808077225848733881563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanH1_exact : hsum (-q11EdgeS004G032082E0AtanDown ^ 2) 1 5 = q11EdgeS004G032082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge8 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (-506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E0AtanH1 = N3.frac (2466445276609328488688256300337314733863099632676123862784715462773503212489415808077225848733881563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ea21b742505960e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E0AtanH2 = N3.frac (1224058850565496917976272290041397145645061013927086373268222693953894541613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46af947fe6995593
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-506307257233866888409 : Int) * (1224058850565496917976272290041397145645061013927086373268222693953894541613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-619749879322656477993770288517958503024090645810086504117594261160570787224027199295361677863717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH2) = N3.frac (-619749879322656477993770288517958503024090645810086504117594261160570787224027199295361677863717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-619749879322656477993770288517958503024090645810086504117594261160570787224027199295361677863717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466445276609328488688256300337314733863099632676123862784715462773503212489415808077225848733881563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH2)) = N3.frac (2466445276609328488688256300337314733863099632676123862784715462773503212489415808077225848733881563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466445276609328488688256300337314733863099632676123862784715462773503212489415808077225848733881563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466445276609328488688256300337314733863099632676123862784715462773503212489415808077225848733881563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH2)) = q11EdgeS004G032082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E0AtanDown ^ 2) 1 4 q11EdgeS004G032082E0AtanH2 q11EdgeS004G032082E0AtanH1 q11EdgeS004G032082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e4024e2a9c9c516 : q11EdgeS004G032082E0AtanH0 = N3.frac (8946247048428020767907768525451346909499802883190798443060597980796405137185435267462963865230154440289858951201138521044573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanH0_exact : hsum (-q11EdgeS004G032082E0AtanDown ^ 2) 0 6 = q11EdgeS004G032082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge8 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (-506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E0AtanH0 = N3.frac (8946247048428020767907768525451346909499802883190798443060597980796405137185435267462963865230154440289858951201138521044573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e4024e2a9c9c516
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E0AtanH1 = N3.frac (2466445276609328488688256300337314733863099632676123862784715462773503212489415808077225848733881563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ea21b742505960e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-506307257233866888409 : Int) * (2466445276609328488688256300337314733863099632676123862784715462773503212489415808077225848733881563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1248779143117495249991405539089235052627688962461028897636689616938873102919471928757283885523145635545539684431543503267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH1) = N3.frac (-1248779143117495249991405539089235052627688962461028897636689616938873102919471928757283885523145635545539684431543503267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1248779143117495249991405539089235052627688962461028897636689616938873102919471928757283885523145635545539684431543503267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946247048428020767907768525451346909499802883190798443060597980796405137185435267462963865230154440289858951201138521044573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH1)) = N3.frac (8946247048428020767907768525451346909499802883190798443060597980796405137185435267462963865230154440289858951201138521044573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946247048428020767907768525451346909499802883190798443060597980796405137185435267462963865230154440289858951201138521044573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946247048428020767907768525451346909499802883190798443060597980796405137185435267462963865230154440289858951201138521044573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082E0AtanDown ^ 2)) * q11EdgeS004G032082E0AtanH1)) = q11EdgeS004G032082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E0AtanDown ^ 2) 0 5 q11EdgeS004G032082E0AtanH1 q11EdgeS004G032082E0AtanH0 q11EdgeS004G032082E0AtanH1_exact hBridge33
theorem q11EdgeS004G032082E0AtanP0_exact : (q11EdgeS004G032082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G032082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8640850b382949bb : q11EdgeS004G032082E0AtanP1 = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanP1_exact : (q11EdgeS004G032082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G032082E0AtanP1 = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8640850b382949bb
  have hBridge2 : q11EdgeS004G032082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge10 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (506307257233866888409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E0AtanP0 * (q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (506307257233866888409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (506307257233866888409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E0AtanP0 * (q11EdgeS004G032082E0AtanDown ^ 2)) = q11EdgeS004G032082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0AtanDown ^ 2) 0 q11EdgeS004G032082E0AtanP0 q11EdgeS004G032082E0AtanP1 q11EdgeS004G032082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0ac7b48319f85e20 : q11EdgeS004G032082E0AtanP2 = N3.frac (256347038727681054601665489720107658551281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanP2_exact : (q11EdgeS004G032082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G032082E0AtanP2 = N3.frac (256347038727681054601665489720107658551281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0ac7b48319f85e20
  have hBridge2 : q11EdgeS004G032082E0AtanP1 = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8640850b382949bb
  have hBridge3 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge10 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (506307257233866888409 : Int) * (506307257233866888409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (256347038727681054601665489720107658551281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E0AtanP1 * (q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (256347038727681054601665489720107658551281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256347038727681054601665489720107658551281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (256347038727681054601665489720107658551281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E0AtanP1 * (q11EdgeS004G032082E0AtanDown ^ 2)) = q11EdgeS004G032082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0AtanDown ^ 2) 1 q11EdgeS004G032082E0AtanP1 q11EdgeS004G032082E0AtanP2 q11EdgeS004G032082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1578e1f90962d564 : q11EdgeS004G032082E0AtanP3 = N3.frac (129790366078236049026340668267620545375710431372095708231001929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanP3_exact : (q11EdgeS004G032082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G032082E0AtanP3 = N3.frac (129790366078236049026340668267620545375710431372095708231001929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1578e1f90962d564
  have hBridge2 : q11EdgeS004G032082E0AtanP2 = N3.frac (256347038727681054601665489720107658551281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0ac7b48319f85e20
  have hBridge3 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge10 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256347038727681054601665489720107658551281 : Int) * (506307257233866888409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (129790366078236049026340668267620545375710431372095708231001929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E0AtanP2 * (q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (129790366078236049026340668267620545375710431372095708231001929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129790366078236049026340668267620545375710431372095708231001929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (129790366078236049026340668267620545375710431372095708231001929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E0AtanP2 * (q11EdgeS004G032082E0AtanDown ^ 2)) = q11EdgeS004G032082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0AtanDown ^ 2) 2 q11EdgeS004G032082E0AtanP2 q11EdgeS004G032082E0AtanP3 q11EdgeS004G032082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e71ef35f571f22f6 : q11EdgeS004G032082E0AtanP4 = N3.frac (65713804264451210441226153539330166413382084367629516808706068787026303923706740961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanP4_exact : (q11EdgeS004G032082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G032082E0AtanP4 = N3.frac (65713804264451210441226153539330166413382084367629516808706068787026303923706740961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e71ef35f571f22f6
  have hBridge2 : q11EdgeS004G032082E0AtanP3 = N3.frac (129790366078236049026340668267620545375710431372095708231001929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1578e1f90962d564
  have hBridge3 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge10 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129790366078236049026340668267620545375710431372095708231001929 : Int) * (506307257233866888409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (65713804264451210441226153539330166413382084367629516808706068787026303923706740961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E0AtanP3 * (q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (65713804264451210441226153539330166413382084367629516808706068787026303923706740961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65713804264451210441226153539330166413382084367629516808706068787026303923706740961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (65713804264451210441226153539330166413382084367629516808706068787026303923706740961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E0AtanP3 * (q11EdgeS004G032082E0AtanDown ^ 2)) = q11EdgeS004G032082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0AtanDown ^ 2) 3 q11EdgeS004G032082E0AtanP3 q11EdgeS004G032082E0AtanP4 q11EdgeS004G032082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c65c8a63c79fe59b : q11EdgeS004G032082E0AtanP5 = N3.frac (33271375999537477897672253073042310677027839650322907936735598946168857115156855895046697214967256421049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanP5_exact : (q11EdgeS004G032082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G032082E0AtanP5 = N3.frac (33271375999537477897672253073042310677027839650322907936735598946168857115156855895046697214967256421049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c65c8a63c79fe59b
  have hBridge2 : q11EdgeS004G032082E0AtanP4 = N3.frac (65713804264451210441226153539330166413382084367629516808706068787026303923706740961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e71ef35f571f22f6
  have hBridge3 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge10 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65713804264451210441226153539330166413382084367629516808706068787026303923706740961 : Int) * (506307257233866888409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (33271375999537477897672253073042310677027839650322907936735598946168857115156855895046697214967256421049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E0AtanP4 * (q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (33271375999537477897672253073042310677027839650322907936735598946168857115156855895046697214967256421049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33271375999537477897672253073042310677027839650322907936735598946168857115156855895046697214967256421049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (33271375999537477897672253073042310677027839650322907936735598946168857115156855895046697214967256421049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E0AtanP4 * (q11EdgeS004G032082E0AtanDown ^ 2)) = q11EdgeS004G032082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0AtanDown ^ 2) 4 q11EdgeS004G032082E0AtanP4 q11EdgeS004G032082E0AtanP5 q11EdgeS004G032082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_20775afff5f5c3e3 : q11EdgeS004G032082E0AtanP6 = N3.frac (16845539126722526881166277317530093694116571803230809697000543727943769455281450937986827233957790696773714694603355201721041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanP6_exact : (q11EdgeS004G032082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G032082E0AtanP6 = N3.frac (16845539126722526881166277317530093694116571803230809697000543727943769455281450937986827233957790696773714694603355201721041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_20775afff5f5c3e3
  have hBridge2 : q11EdgeS004G032082E0AtanP5 = N3.frac (33271375999537477897672253073042310677027839650322907936735598946168857115156855895046697214967256421049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c65c8a63c79fe59b
  have hBridge3 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22501272347 : Int) * (22501272347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (506307257233866888409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E0AtanDown ^ 2) = (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanDown) := pow_two q11EdgeS004G032082E0AtanDown
  have hBridge10 : (q11EdgeS004G032082E0AtanDown ^ 2) = N3.frac (506307257233866888409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33271375999537477897672253073042310677027839650322907936735598946168857115156855895046697214967256421049 : Int) * (506307257233866888409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16845539126722526881166277317530093694116571803230809697000543727943769455281450937986827233957790696773714694603355201721041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E0AtanP5 * (q11EdgeS004G032082E0AtanDown ^ 2)) = N3.frac (16845539126722526881166277317530093694116571803230809697000543727943769455281450937986827233957790696773714694603355201721041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16845539126722526881166277317530093694116571803230809697000543727943769455281450937986827233957790696773714694603355201721041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16845539126722526881166277317530093694116571803230809697000543727943769455281450937986827233957790696773714694603355201721041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E0AtanP5 * (q11EdgeS004G032082E0AtanDown ^ 2)) = q11EdgeS004G032082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E0AtanDown ^ 2) 5 q11EdgeS004G032082E0AtanP5 q11EdgeS004G032082E0AtanP6 q11EdgeS004G032082E0AtanP5_exact hBridge19
def q11EdgeS004G032082E0AtanSeries : QI := ⟨((3163668487207377979838232073576478008715718381461938167049626145711955475072819171718477627904792373510870992374328014963027482168358136120444563106796526623773 : Rat) / (45045 * 2 ^ 520)), ((3163668487347997143289842732860658482823123893517016911908537399157819808309554258532780720098659981535460202453126185156123004259302422148798060486381545464803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G032082E0AtanShifted : QI := ⟨((7138189366011730905443400027504259822354139772055274542065686947578413183721584510670310139970925655255397267003306004056238423879503502595970193204624652903291641320833507213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1427637873205028278783195673694372932553505516605924701801406091259635233967976835034944929921025747591197090264094958219534192921505004139599132355721161601610528172464939031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G032082E0AtanPositive : QI := ⟨((3204636722487071107211398051878706758832381046180460609776150374074888196868963495486776259618951722706138274935475660662511650170441414941821622040001827227086455773964263401 : Rat) / (859165191650390625 * 2 ^ 520)), ((16023183612448766024603293540327479489842665106823451617727894699576208897184254571776240981158485978893638009648957266733421636923491564510438674434544995005236870173944225907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G032082E0AtanValue : QI := ⟨((1194824756989 : Rat) / 1099511627776), ((1194824756991 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0ee2086c0adf08fb : q11EdgeS004G032082E0AtanSeries.lo = N3.frac (3163668487207377979838232073576478008715718381461938167049626145711955475072819171718477627904792373510870992374328014963027482168358136120444563106796526623773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae9f07ea79474b20 : q11EdgeS004G032082E0AtanSeries.hi = N3.frac (3163668487347997143289842732860658482823123893517016911908537399157819808309554258532780720098659981535460202453126185156123004259302422148798060486381545464803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanSeries_exact : atser q11EdgeS004G032082E0AtanRatio = q11EdgeS004G032082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082E0AtanRatio q11EdgeS004G032082E0AtanDown q11EdgeS004G032082E0AtanUp q11EdgeS004G032082E0AtanH0 q11EdgeS004G032082E0AtanP6 q11EdgeS004G032082E0AtanSeries
    q11EdgeS004G032082E0AtanDown_exact q11EdgeS004G032082E0AtanUp_exact q11EdgeS004G032082E0AtanH0_exact q11EdgeS004G032082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E0AtanDown = N3.frac (22501272347) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082E0AtanUp = N3.frac (5625318087) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G032082E0AtanH0 = N3.frac (8946247048428020767907768525451346909499802883190798443060597980796405137185435267462963865230154440289858951201138521044573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e4024e2a9c9c516
  have hBridge7 : q11EdgeS004G032082E0AtanP6 = N3.frac (16845539126722526881166277317530093694116571803230809697000543727943769455281450937986827233957790696773714694603355201721041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_20775afff5f5c3e3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22501272347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22501272347 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G032082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22501272347 : Int) * (8946247048428020767907768525451346909499802883190798443060597980796405137185435267462963865230154440289858951201138521044573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (201301941320223793524864776968215357908631826217491984131690087390578187950359375994922937667363508897833465883192600638496727999322831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanH0) = N3.frac (201301941320223793524864776968215357908631826217491984131690087390578187950359375994922937667363508897833465883192600638496727999322831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22501272347 : Int) * (16845539126722526881166277317530093694116571803230809697000543727943769455281450937986827233957790696773714694603355201721041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (379046063722428122853150910913873235579744293710477343493537783429545430815067765092960207489720935170528248574146026533904266661353227 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanP6) = N3.frac (379046063722428122853150910913873235579744293710477343493537783429545430815067765092960207489720935170528248574146026533904266661353227) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (379046063722428122853150910913873235579744293710477343493537783429545430815067765092960207489720935170528248574146026533904266661353227 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (379046063722428122853150910913873235579744293710477343493537783429545430815067765092960207489720935170528248574146026533904266661353227 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanP6) / (13 : Rat)) = N3.frac (379046063722428122853150910913873235579744293710477343493537783429545430815067765092960207489720935170528248574146026533904266661353227) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((201301941320223793524864776968215357908631826217491984131690087390578187950359375994922937667363508897833465883192600638496727999322831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (379046063722428122853150910913873235579744293710477343493537783429545430815067765092960207489720935170528248574146026533904266661353227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3163668487207377979838232073576478008715718381461938167049626145711955475072819171718477627904792373510870992374328014963027482168358136120444563106796526623773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanH0) - ((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanP6) / (13 : Rat))) = N3.frac (3163668487207377979838232073576478008715718381461938167049626145711955475072819171718477627904792373510870992374328014963027482168358136120444563106796526623773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((201301941320223793524864776968215357908631826217491984131690087390578187950359375994922937667363508897833465883192600638496727999322831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (379046063722428122853150910913873235579744293710477343493537783429545430815067765092960207489720935170528248574146026533904266661353227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3163668487207377979840858862798074435607090717274571308572193773667369083063229388557644377740340793122965206612231781043759242930976968084324519674759704486883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanH0) + ((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanP6) / (13 : Rat))) = N3.frac (3163668487207377979840858862798074435607090717274571308572193773667369083063229388557644377740340793122965206612231781043759242930976968084324519674759704486883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5625318087 : Int) * 1099511627776 - (22501272347 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G032082E0AtanUp - q11EdgeS004G032082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3163668487207377979840858862798074435607090717274571308572193773667369083063229388557644377740340793122965206612231781043759242930976968084324519674759704486883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3163668487347997143289842732860658482823123893517016911908537399157819808309554258532780720098659981535460202453126185156123004259302422148798060486381545464803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanH0) + ((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G032082E0AtanUp - q11EdgeS004G032082E0AtanDown)) = N3.frac (3163668487347997143289842732860658482823123893517016911908537399157819808309554258532780720098659981535460202453126185156123004259302422148798060486381545464803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G032082E0AtanSeries.lo = N3.frac (3163668487207377979838232073576478008715718381461938167049626145711955475072819171718477627904792373510870992374328014963027482168358136120444563106796526623773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ee2086c0adf08fb
  have hBridge52 : q11EdgeS004G032082E0AtanSeries.hi = N3.frac (3163668487347997143289842732860658482823123893517016911908537399157819808309554258532780720098659981535460202453126185156123004259302422148798060486381545464803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae9f07ea79474b20
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3163668487207377979838232073576478008715718381461938167049626145711955475072819171718477627904792373510870992374328014963027482168358136120444563106796526623773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3163668487207377979838232073576478008715718381461938167049626145711955475072819171718477627904792373510870992374328014963027482168358136120444563106796526623773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanH0) - ((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanP6) / (13 : Rat))) = q11EdgeS004G032082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3163668487347997143289842732860658482823123893517016911908537399157819808309554258532780720098659981535460202453126185156123004259302422148798060486381545464803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3163668487347997143289842732860658482823123893517016911908537399157819808309554258532780720098659981535460202453126185156123004259302422148798060486381545464803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanH0) + ((q11EdgeS004G032082E0AtanDown * q11EdgeS004G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G032082E0AtanUp - q11EdgeS004G032082E0AtanDown)) = q11EdgeS004G032082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_68f2e4b584eac617 : q11EdgeS004G032082E0AtanShifted.lo = N3.frac (7138189366011730905443400027504259822354139772055274542065686947578413183721584510670310139970925655255397267003306004056238423879503502595970193204624652903291641320833507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36691f2f61f34de0 : q11EdgeS004G032082E0AtanShifted.hi = N3.frac (1427637873205028278783195673694372932553505516605924701801406091259635233967976835034944929921025747591197090264094958219534192921505004139599132355721161601610528172464939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanShifted_exact : atanS q11EdgeS004G032082E0AtanReduced = q11EdgeS004G032082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082E0AtanReduced q11EdgeS004G032082E0AtanRatio q11EdgeS004G032082E0AtanIndex q11EdgeS004G032082E0AtanSeries q11EdgeS004G032082E0AtanShifted
    q11EdgeS004G032082E0AtanIndex_exact q11EdgeS004G032082E0AtanRatio_exact q11EdgeS004G032082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082E0AtanSeries.lo = N3.frac (3163668487207377979838232073576478008715718381461938167049626145711955475072819171718477627904792373510870992374328014963027482168358136120444563106796526623773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ee2086c0adf08fb
  have hBridge9 : q11EdgeS004G032082E0AtanSeries.hi = N3.frac (3163668487347997143289842732860658482823123893517016911908537399157819808309554258532780720098659981535460202453126185156123004259302422148798060486381545464803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae9f07ea79474b20
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3163668487207377979838232073576478008715718381461938167049626145711955475072819171718477627904792373510870992374328014963027482168358136120444563106796526623773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7138189366011730905443400027504259822354139772055274542065686947578413183721584510670310139970925655255397267003306004056238423879503502595970193204624652903291641320833507213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G032082E0AtanSeries.lo) = N3.frac (7138189366011730905443400027504259822354139772055274542065686947578413183721584510670310139970925655255397267003306004056238423879503502595970193204624652903291641320833507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3163668487347997143289842732860658482823123893517016911908537399157819808309554258532780720098659981535460202453126185156123004259302422148798060486381545464803 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1427637873205028278783195673694372932553505516605924701801406091259635233967976835034944929921025747591197090264094958219534192921505004139599132355721161601610528172464939031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G032082E0AtanSeries.hi) = N3.frac (1427637873205028278783195673694372932553505516605924701801406091259635233967976835034944929921025747591197090264094958219534192921505004139599132355721161601610528172464939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082E0AtanShifted.lo = N3.frac (7138189366011730905443400027504259822354139772055274542065686947578413183721584510670310139970925655255397267003306004056238423879503502595970193204624652903291641320833507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68f2e4b584eac617
  have hBridge21 : q11EdgeS004G032082E0AtanShifted.hi = N3.frac (1427637873205028278783195673694372932553505516605924701801406091259635233967976835034944929921025747591197090264094958219534192921505004139599132355721161601610528172464939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36691f2f61f34de0
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7138189366011730905443400027504259822354139772055274542065686947578413183721584510670310139970925655255397267003306004056238423879503502595970193204624652903291641320833507213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7138189366011730905443400027504259822354139772055274542065686947578413183721584510670310139970925655255397267003306004056238423879503502595970193204624652903291641320833507213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G032082E0AtanSeries.lo) = q11EdgeS004G032082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1427637873205028278783195673694372932553505516605924701801406091259635233967976835034944929921025747591197090264094958219534192921505004139599132355721161601610528172464939031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1427637873205028278783195673694372932553505516605924701801406091259635233967976835034944929921025747591197090264094958219534192921505004139599132355721161601610528172464939031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G032082E0AtanSeries.hi) = q11EdgeS004G032082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bfb20d1f0a4179cb : q11EdgeS004G032082E0AtanPositive.lo = N3.frac (3204636722487071107211398051878706758832381046180460609776150374074888196868963495486776259618951722706138274935475660662511650170441414941821622040001827227086455773964263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_428a7e92134c6ac9 : q11EdgeS004G032082E0AtanPositive.hi = N3.frac (16023183612448766024603293540327479489842665106823451617727894699576208897184254571776240981158485978893638009648957266733421636923491564510438674434544995005236870173944225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E0AtanPositive_exact : atanP q11EdgeS004G032082E0AtanMagnitude = q11EdgeS004G032082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082E0AtanMagnitude q11EdgeS004G032082E0AtanReduced q11EdgeS004G032082E0AtanShifted q11EdgeS004G032082E0AtanPositive
    q11EdgeS004G032082E0AtanReduced_exact q11EdgeS004G032082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E0AtanMagnitude = N3.frac (738189760394549504569) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (1 : Int) * 388173723612500000000 < (738189760394549504569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350016036782049504568 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082E0AtanShifted.lo = N3.frac (7138189366011730905443400027504259822354139772055274542065686947578413183721584510670310139970925655255397267003306004056238423879503502595970193204624652903291641320833507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68f2e4b584eac617
  have hBridge24 : q11EdgeS004G032082E0AtanShifted.hi = N3.frac (1427637873205028278783195673694372932553505516605924701801406091259635233967976835034944929921025747591197090264094958219534192921505004139599132355721161601610528172464939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36691f2f61f34de0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1427637873205028278783195673694372932553505516605924701801406091259635233967976835034944929921025747591197090264094958219534192921505004139599132355721161601610528172464939031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3204636722487071107211398051878706758832381046180460609776150374074888196868963495486776259618951722706138274935475660662511650170441414941821622040001827227086455773964263401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082E0AtanShifted.hi) = N3.frac (3204636722487071107211398051878706758832381046180460609776150374074888196868963495486776259618951722706138274935475660662511650170441414941821622040001827227086455773964263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7138189366011730905443400027504259822354139772055274542065686947578413183721584510670310139970925655255397267003306004056238423879503502595970193204624652903291641320833507213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16023183612448766024603293540327479489842665106823451617727894699576208897184254571776240981158485978893638009648957266733421636923491564510438674434544995005236870173944225907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082E0AtanShifted.lo) = N3.frac (16023183612448766024603293540327479489842665106823451617727894699576208897184254571776240981158485978893638009648957266733421636923491564510438674434544995005236870173944225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082E0AtanPositive.lo = N3.frac (3204636722487071107211398051878706758832381046180460609776150374074888196868963495486776259618951722706138274935475660662511650170441414941821622040001827227086455773964263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfb20d1f0a4179cb
  have hBridge46 : q11EdgeS004G032082E0AtanPositive.hi = N3.frac (16023183612448766024603293540327479489842665106823451617727894699576208897184254571776240981158485978893638009648957266733421636923491564510438674434544995005236870173944225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_428a7e92134c6ac9
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3204636722487071107211398051878706758832381046180460609776150374074888196868963495486776259618951722706138274935475660662511650170441414941821622040001827227086455773964263401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3204636722487071107211398051878706758832381046180460609776150374074888196868963495486776259618951722706138274935475660662511650170441414941821622040001827227086455773964263401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082E0AtanShifted.hi) = q11EdgeS004G032082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16023183612448766024603293540327479489842665106823451617727894699576208897184254571776240981158485978893638009648957266733421636923491564510438674434544995005236870173944225907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16023183612448766024603293540327479489842665106823451617727894699576208897184254571776240981158485978893638009648957266733421636923491564510438674434544995005236870173944225907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082E0AtanShifted.lo) = q11EdgeS004G032082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082E0AtanValue_exact : atanI q11EdgeS004G032082E0AtanArgument = q11EdgeS004G032082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082E0AtanArgument q11EdgeS004G032082E0AtanMagnitude q11EdgeS004G032082E0AtanPositive q11EdgeS004G032082E0AtanValue
    q11EdgeS004G032082E0AtanMagnitude_exact q11EdgeS004G032082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E0AtanArgument = N3.frac (738189760394549504569) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (0 : Int) * 388173723612500000000 ≤ (738189760394549504569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 738189760394549504569 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082E0AtanPositive.lo = N3.frac (3204636722487071107211398051878706758832381046180460609776150374074888196868963495486776259618951722706138274935475660662511650170441414941821622040001827227086455773964263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bfb20d1f0a4179cb
  have hBridge10 : q11EdgeS004G032082E0AtanPositive.hi = N3.frac (16023183612448766024603293540327479489842665106823451617727894699576208897184254571776240981158485978893638009648957266733421636923491564510438674434544995005236870173944225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_428a7e92134c6ac9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1194824756989 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3204636722487071107211398051878706758832381046180460609776150374074888196868963495486776259618951722706138274935475660662511650170441414941821622040001827227086455773964263401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32086829452959333553780902419774635253395817073349750236451703131169499508925065698905584101968565440567066099382947799013622763224756708320155073833808314081172486331826176 rfl
  have hInt13 : (3204636722487071107211398051878706758832381046180460609776150374074888196868963495486776259618951722706138274935475660662511650170441414941821622040001827227086455773964263401 : Int) * 1099511627776 < ((1194824756989 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2916910769200674877141101695452209440978577002206847318609045490386637437672046240795432442074438489736666747631135920173190203658963393893423515431435030085918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G032082E0AtanPositive.lo) = N3.frac (1194824756989) 1099511627776 := root129_rdn_cert (1194824756989 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1194824756991 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16023183612448766024603293540327479489842665106823451617727894699576208897184254571776240981158485978893638009648957266733421636923491564510438674434544995005236870173944225907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 160434244813949981346548915079976413756965345620579269356557131122382539563344150297172021717143204739139829636583377691183934347822562707932044623878689405000089241839992831 rfl
  have hInt17 : (16023183612448766024603293540327479489842665106823451617727894699576208897184254571776240981158485978893638009648957266733421636923491564510438674434544995005236870173944225907 : Int) * 1099511627776 ≤ (1194824756991 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14584553748454221072127864074279943967402898750780406074870928836466652146341512382174518109164892071147029239016010962169835197763118190300786307902465502594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G032082E0AtanPositive.hi) = N3.frac (1194824756991) 1099511627776 := root129_rup_cert (1194824756991 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082E0AtanValue.lo = N3.frac (1194824756989) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G032082E0AtanValue.hi = N3.frac (1194824756991) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194824756989 : Int) * 1099511627776 = (1194824756989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082E0AtanPositive.lo) = q11EdgeS004G032082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1194824756991 : Int) * 1099511627776 = (1194824756991 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082E0AtanPositive.hi) = q11EdgeS004G032082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082E0 : EV := ⟨⟨((592370162929 : Rat) / 1099511627776), ((296185081467 : Rat) / 549755813888)⟩, ⟨((1591542524463 : Rat) / 2199023255552), ((1591542524465 : Rat) / 2199023255552)⟩, ⟨((1194824756989 : Rat) / 1099511627776), ((1194824756991 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G032082E0AtU_exact : edge q11EdgeS004G032082E0U q11EdgeS004G032082Y = q11EdgeS004G032082E0 := by
  refine q11Edge082_exact q11EdgeS004G032082E0U q11EdgeS004G032082Y q11EdgeS004G032082E0LogArgument q11EdgeS004G032082E0AtanArgument q11EdgeS004G032082E0LogValue q11EdgeS004G032082E0AtanValue q11EdgeS004G032082E0
    q11EdgeS004G032082E0LogArgument_exact q11EdgeS004G032082E0AtanArgument_exact q11EdgeS004G032082E0LogValue_exact q11EdgeS004G032082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E0U = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge5 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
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
  have hInt17 : 0 < (404445669809923405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404445669809923404999 rfl
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (738189760394549504569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 738189760394549504569 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082E0LogValue.lo = N3.frac (1591542524463) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G032082E0LogValue.hi = N3.frac (1591542524465) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1591542524463 : Int) * (2199023255552 : Int) = (1591542524463 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.lo) = N3.frac (1591542524463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1591542524465 : Int) * (2199023255552 : Int) = (1591542524465 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.hi) = N3.frac (1591542524465) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082E0AtanValue.lo = N3.frac (1194824756989) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G032082E0AtanValue.hi = N3.frac (1194824756991) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1591542524463 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-607480731089 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.lo) - (1 : Rat)) = N3.frac (-607480731089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (738189760394549504569 : Int) * (-607480731089 : Int) * (889385433519327007098860994560000 : Int) = (-448436055326894670126378865845641 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.lo) - (1 : Rat))) = N3.frac (-448436055326894670126378865845641) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (1194824756989 : Int) * (2779329479747896897183940608 : Int) = (2898747343655128523142265625 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082E0AtanValue.lo) = N3.frac (2898747343655128523142265625) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-448436055326894670126378865845641 : Int) * 2779329479747896897183940608 + (2898747343655128523142265625 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (479163094642746457279146134154359 : Int) * 889385433519327007098860994560000 * 2779329479747896897183940608 := rfl
  have hBridge57 : ((q11EdgeS004G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E0AtanValue.lo)) = N3.frac (479163094642746457279146134154359) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1591542524465 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-607480731087 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.hi) - (1 : Rat)) = N3.frac (-607480731087) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (738189760394549504569 : Int) * (-607480731087 : Int) * (889385433519327007098860994560000 : Int) = (-448436055325418290605589766836503 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.hi) - (1 : Rat))) = N3.frac (-448436055325418290605589766836503) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (1194824756991 : Int) * (2779329479747896897183940608 : Int) = (2898747343659980694687421875 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082E0AtanValue.hi) = N3.frac (2898747343659980694687421875) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-448436055325418290605589766836503 : Int) * 2779329479747896897183940608 + (2898747343659980694687421875 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (479163094645775531694385233163497 : Int) * 889385433519327007098860994560000 * 2779329479747896897183940608 := rfl
  have hBridge77 : ((q11EdgeS004G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E0AtanValue.hi)) = N3.frac (479163094645775531694385233163497) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (592370162929 : Int) * 889385433519327007098860994560000 ≤ (479163094642746457279146134154359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308665368668983025606750669635584 rfl
  have hInt80 : (479163094642746457279146134154359 : Int) * 1099511627776 < ((592370162929 : Int)+1) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580720064850343981492110324924415 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E0AtanValue.lo))) = N3.frac (592370162929) 1099511627776 := root129_rdn_cert (592370162929 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((592370162934 : Int)-1) * 889385433519327007098860994560000 < (479163094645775531694385233163497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81626175545852088988257770012671 rfl
  have hInt84 : (479163094645775531694385233163497 : Int) * 1099511627776 ≤ (592370162934 : Int) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 807759257973474918110603224547328 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E0AtanValue.hi))) = N3.frac (592370162934) 1099511627776 := root129_rup_cert (592370162934 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082E0.g.lo = N3.frac (592370162929) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (592370162929 : Int) * 1099511627776 = (592370162929 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E0AtanValue.lo))) = q11EdgeS004G032082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082E0.g.hi = N3.frac (296185081467) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (592370162934 : Int) * 549755813888 = (296185081467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E0AtanValue.hi))) = q11EdgeS004G032082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082E0.l.lo = N3.frac (1591542524463) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1591542524463 : Int) * 2199023255552 = (1591542524463 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.lo) = q11EdgeS004G032082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082E0.l.hi = N3.frac (1591542524465) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1591542524465 : Int) * 2199023255552 = (1591542524465 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E0LogValue.hi) = q11EdgeS004G032082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082E0.a.lo = N3.frac (1194824756989) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1194824756989 : Int) * 1099511627776 = (1194824756989 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G032082E0AtanValue.lo = q11EdgeS004G032082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082E0.a.hi = N3.frac (1194824756991) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1194824756991 : Int) * 1099511627776 = (1194824756991 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G032082E0AtanValue.hi = q11EdgeS004G032082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082E0_exact : edge (q11EdgeS004G032082X) q11EdgeS004G032082Y = q11EdgeS004G032082E0 := by
  rw [q11EdgeS004G032082E0U_exact]
  exact q11EdgeS004G032082E0AtU_exact

end Li2Lean.P0.Q11Data
end
