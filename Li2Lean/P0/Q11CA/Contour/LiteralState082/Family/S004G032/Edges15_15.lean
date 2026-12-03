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
def q11EdgeS004G032082E2U : Rat := ((-70701579225297305431 : Rat) / 404445669809923405000)
def q11EdgeS004G032082E2LogArgument : Rat := ((155677553008144531577749076932469302095761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082E2AtanArgument : Rat := ((-70701579225297305431 : Rat) / 388173723612500000000)
theorem q11EdgeS004G032082E2U_exact : q11EdgeS004G032082X - 2 = q11EdgeS004G032082E2U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 1 - (2 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (-70701579225297305431 : Int) * 404445669809923405000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082X - (2 : Rat)) = N3.frac (-70701579225297305431) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082E2U = N3.frac (-70701579225297305431) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-70701579225297305431 : Int) * 404445669809923405000 = (-70701579225297305431 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X - (2 : Rat)) = q11EdgeS004G032082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082E2LogArgument_exact : q11EdgeS004G032082E2U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082E2LogArgument := by
  have hBridge1 : q11EdgeS004G032082E2U = N3.frac (-70701579225297305431) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70701579225297305431 : Int) * (-70701579225297305431 : Int) * (163576299827997588403941811966794025000000 : Int) = (4998713304950991527592826932469302095761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082E2U * q11EdgeS004G032082E2U) = N3.frac (4998713304950991527592826932469302095761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2U ^ 2) = (q11EdgeS004G032082E2U * q11EdgeS004G032082E2U) := pow_two q11EdgeS004G032082E2U
  have hBridge8 : (q11EdgeS004G032082E2U ^ 2) = N3.frac (4998713304950991527592826932469302095761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4998713304950991527592826932469302095761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (155677553008144531577749076932469302095761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082E2U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (155677553008144531577749076932469302095761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082E2LogArgument = N3.frac (155677553008144531577749076932469302095761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155677553008144531577749076932469302095761 : Int) * 163576299827997588403941811966794025000000 = (155677553008144531577749076932469302095761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082E2U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082E2AtanArgument_exact : q11EdgeS004G032082E2U / q11EdgeS004G032082Y = q11EdgeS004G032082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G032082E2U = N3.frac (-70701579225297305431) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70701579225297305431 : Int) * 80889133961984681 * (388173723612500000000 : Int) = (-70701579225297305431 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082E2U / q11EdgeS004G032082Y) = N3.frac (-70701579225297305431) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082E2AtanArgument = N3.frac (-70701579225297305431) (388173723612500000000) := rfl
  have hInt10 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-70701579225297305431 : Int) * 388173723612500000000 = (-70701579225297305431 : Int) * 388173723612500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082E2U / q11EdgeS004G032082Y) = q11EdgeS004G032082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082E2LogK : Int := 0
def q11EdgeS004G032082E2LogDown : Rat := ((130802322751 : Rat) / 137438953472)
def q11EdgeS004G032082E2LogUp : Rat := ((1046418582009 : Rat) / 1099511627776)
def q11EdgeS004G032082E2LogY : Rat := ((-6636630721 : Rat) / 268241276223)
theorem q11EdgeS004G032082E2LogK_exact : logRed q11EdgeS004G032082E2LogArgument = q11EdgeS004G032082E2LogK := by
  have hBridge1 : q11EdgeS004G032082E2LogArgument = N3.frac (155677553008144531577749076932469302095761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (26677661231997514014766274958924908065841 : Int) * 155677553008144531577749076932469302095761 + (-25389454492763699509588163186766311548011 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082E2LogArgument.num = (155677553008144531577749076932469302095761 : Int) ∧ q11EdgeS004G032082E2LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (26677661231997514014766274958924908065841) (-25389454492763699509588163186766311548011) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 155677553008144531577749076932469302095761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (155677553008144531577749076932469302095761 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 155677553008144531577749076932469302095761 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 163576299827997588403941811966794025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (163576299827997588403941811966794025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 163576299827997588403941811966794025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155677553008144531577749076932469302095761 : Int) * 1 * (163576299827997588403941811966794025000000 : Int) = (155677553008144531577749076932469302095761 : Int) * 163576299827997588403941811966794025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082E2LogArgument / pow2z (0 : Int)) = N3.frac (155677553008144531577749076932469302095761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (155677553008144531577749076932469302095761 : Int) * 3 ≤ (4 : Int) * 163576299827997588403941811966794025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187272540287556758882520017069768193712717 rfl
  have hBridge42 : (q11EdgeS004G032082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt45 : (2 : Int) * 163576299827997588403941811966794025000000 ≤ (155677553008144531577749076932469302095761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139880059368438417925363606863819856287283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G032082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 155677553008144531577749076932469302095761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G032082E2LogDown_exact : rdn (q11EdgeS004G032082E2LogArgument / pow2z q11EdgeS004G032082E2LogK) = q11EdgeS004G032082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G032082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G032082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E2LogArgument = N3.frac (155677553008144531577749076932469302095761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155677553008144531577749076932469302095761 : Int) * 1 * (163576299827997588403941811966794025000000 : Int) = (155677553008144531577749076932469302095761 : Int) * 163576299827997588403941811966794025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E2LogArgument / pow2z q11EdgeS004G032082E2LogK) = N3.frac (155677553008144531577749076932469302095761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163576299827997588403941811966794025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046418582008 : Int) * 163576299827997588403941811966794025000000 ≤ (155677553008144531577749076932469302095761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40828544827506284066005952153963139457536 rfl
  have hInt18 : (155677553008144531577749076932469302095761 : Int) * 1099511627776 < ((1046418582008 : Int)+1) * 163576299827997588403941811966794025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122747755000491304337935859812830885542463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082E2LogArgument / pow2z q11EdgeS004G032082E2LogK)) = N3.frac (1046418582008) 1099511627776 := root129_rdn_cert (1046418582008 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082E2LogDown = N3.frac (130802322751) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046418582008 : Int) * 137438953472 = (130802322751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082E2LogArgument / pow2z q11EdgeS004G032082E2LogK)) = q11EdgeS004G032082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082E2LogUp_exact : rup (q11EdgeS004G032082E2LogArgument / pow2z q11EdgeS004G032082E2LogK) = q11EdgeS004G032082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G032082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G032082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E2LogArgument = N3.frac (155677553008144531577749076932469302095761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155677553008144531577749076932469302095761 : Int) * 1 * (163576299827997588403941811966794025000000 : Int) = (155677553008144531577749076932469302095761 : Int) * 163576299827997588403941811966794025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E2LogArgument / pow2z q11EdgeS004G032082E2LogK) = N3.frac (155677553008144531577749076932469302095761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (163576299827997588403941811966794025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046418582009 : Int)-1) * 163576299827997588403941811966794025000000 < (155677553008144531577749076932469302095761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40828544827506284066005952153963139457535 rfl
  have hInt18 : (155677553008144531577749076932469302095761 : Int) * 1099511627776 ≤ (1046418582009 : Int) * 163576299827997588403941811966794025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122747755000491304337935859812830885542464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082E2LogArgument / pow2z q11EdgeS004G032082E2LogK)) = N3.frac (1046418582009) 1099511627776 := root129_rup_cert (1046418582009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082E2LogUp = N3.frac (1046418582009) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046418582009 : Int) * 1099511627776 = (1046418582009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082E2LogArgument / pow2z q11EdgeS004G032082E2LogK)) = q11EdgeS004G032082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082E2LogY_exact : logCoordinate q11EdgeS004G032082E2LogDown = q11EdgeS004G032082E2LogY := by
  have hBridge1 : q11EdgeS004G032082E2LogDown = N3.frac (130802322751) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((130802322751 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-6636630721 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082E2LogDown - (1 : Rat)) = N3.frac (-6636630721) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((130802322751 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (268241276223 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082E2LogDown + (1 : Rat)) = N3.frac (268241276223) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6636630721 : Int) * 137438953472 * (268241276223 : Int) = (-6636630721 : Int) * 137438953472 * (268241276223 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082E2LogDown - (1 : Rat)) / (q11EdgeS004G032082E2LogDown + (1 : Rat))) = N3.frac (-6636630721) (268241276223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082E2LogDown = ((q11EdgeS004G032082E2LogDown - (1 : Rat)) / (q11EdgeS004G032082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082E2LogDown = N3.frac (-6636630721) (268241276223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt23 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6636630721 : Int) * 268241276223 = (-6636630721 : Int) * 268241276223 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082E2LogDown = q11EdgeS004G032082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082E2LogH0 : Rat := ((106098048261247888300083759765776483739697631862883357448156359707188238600484665946938088083176493870846948698419604 : Rat) / 106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695)
def q11EdgeS004G032082E2LogH1 : Rat := ((491593164749323808128904497429425166919428883609287148131310716286866119368010244485225318749 : Rat) / 1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455)
def q11EdgeS004G032082E2LogH2 : Rat := ((4099550715530680717488491817609995314720320027383705910741171847327904 : Rat) / 20488790870443738468382384299045511438180855426947111908925643684051895)
def q11EdgeS004G032082E2LogH3 : Rat := ((56977309071659942267741993879344299352527406135 : Rat) / 398651269944302706269002559548993101452054490957)
def q11EdgeS004G032082E2LogH4 : Rat := ((87987067641458213935732 : Rat) / 791487204967181636603019)
def q11EdgeS004G032082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082E2LogP1 : Rat := ((44044867326920979841 : Rat) / 71953382269743785145729)
def q11EdgeS004G032082E2LogP2 : Rat := ((1939950337846071260090379354199528385281 : Rat) / 5177289220055879302194838435701209109766941441)
def q11EdgeS004G032082E2LogP3 : Rat := ((85444855251245740414719768416320495884733020563157082120321 : Rat) / 372523470371704335788770623619009298876015553217220216525920794255489)
def q11EdgeS004G032082E2LogP4 : Rat := ((3763407313309086021992528734425357260713214551740446057292531353480843177448961 : Rat) / 26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481)
def q11EdgeS004G032082E2LogP5 : Rat := ((165758775811862830138011685499397551015283323822720360865970140517873298449768064127661164887395201 : Rat) / 1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649)
def q11EdgeS004G032082E2LogP6 : Rat := ((7300823288906336781331163032472919197564847758201858462884697817525110164222934468039108872335102541113970541121143041 : Rat) / 138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121)
theorem q11EdgeS004G032082E2LogH6_exact : hsum (q11EdgeS004G032082E2LogY ^ 2) 6 0 = q11EdgeS004G032082E2LogH6 := by
  have hBridge1 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt2 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge6 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge8 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082E2LogH5_exact : hsum (q11EdgeS004G032082E2LogY ^ 2) 5 1 = q11EdgeS004G032082E2LogH5 := by
  have hBridge1 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt2 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge6 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge8 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44044867326920979841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 71953382269743785145729 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH6)) = q11EdgeS004G032082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 5 0 q11EdgeS004G032082E2LogH6 q11EdgeS004G032082E2LogH5 q11EdgeS004G032082E2LogH6_exact hBridge32
theorem q11EdgeS004G032082E2LogH4_exact : hsum (q11EdgeS004G032082E2LogY ^ 2) 4 2 = q11EdgeS004G032082E2LogH4 := by
  have hBridge1 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt2 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge6 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge8 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E2LogH4 = N3.frac (87987067641458213935732) (791487204967181636603019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (791487204967181636603019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44044867326920979841 : Int) * (1 : Int) * (791487204967181636603019 : Int) = (44044867326920979841 : Int) * 71953382269743785145729 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH5) = N3.frac (44044867326920979841) (791487204967181636603019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (791487204967181636603019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (791487204967181636603019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 791487204967181636603019 + (44044867326920979841 : Int) * 9) * (791487204967181636603019 : Int) = (87987067641458213935732 : Int) * 9 * 791487204967181636603019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH5)) = N3.frac (87987067641458213935732) (791487204967181636603019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (791487204967181636603019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (791487204967181636603019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (87987067641458213935732 : Int) * 791487204967181636603019 = (87987067641458213935732 : Int) * 791487204967181636603019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH5)) = q11EdgeS004G032082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 4 1 q11EdgeS004G032082E2LogH5 q11EdgeS004G032082E2LogH4 q11EdgeS004G032082E2LogH5_exact hBridge32
theorem q11EdgeS004G032082E2LogH3_exact : hsum (q11EdgeS004G032082E2LogY ^ 2) 3 3 = q11EdgeS004G032082E2LogH3 := by
  have hBridge1 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt2 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge6 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge8 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E2LogH3 = N3.frac (56977309071659942267741993879344299352527406135) (398651269944302706269002559548993101452054490957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E2LogH4 = N3.frac (87987067641458213935732) (791487204967181636603019) := rfl
  have hInt19 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (791487204967181636603019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56950181420614672324143222792713300207436355851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44044867326920979841 : Int) * (87987067641458213935732 : Int) * (56950181420614672324143222792713300207436355851 : Int) = (3875378720752849085538726661571306441578612 : Int) * 71953382269743785145729 * 791487204967181636603019 := rfl
  have hBridge23 : ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH4) = N3.frac (3875378720752849085538726661571306441578612) (56950181420614672324143222792713300207436355851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56950181420614672324143222792713300207436355851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398651269944302706269002559548993101452054490957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56950181420614672324143222792713300207436355851 + (3875378720752849085538726661571306441578612 : Int) * 7) * (398651269944302706269002559548993101452054490957 : Int) = (56977309071659942267741993879344299352527406135 : Int) * 7 * 56950181420614672324143222792713300207436355851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH4)) = N3.frac (56977309071659942267741993879344299352527406135) (398651269944302706269002559548993101452054490957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398651269944302706269002559548993101452054490957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398651269944302706269002559548993101452054490957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56977309071659942267741993879344299352527406135 : Int) * 398651269944302706269002559548993101452054490957 = (56977309071659942267741993879344299352527406135 : Int) * 398651269944302706269002559548993101452054490957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH4)) = q11EdgeS004G032082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 3 2 q11EdgeS004G032082E2LogH4 q11EdgeS004G032082E2LogH3 q11EdgeS004G032082E2LogH4_exact hBridge32
theorem q11EdgeS004G032082E2LogH2_exact : hsum (q11EdgeS004G032082E2LogY ^ 2) 2 4 = q11EdgeS004G032082E2LogH2 := by
  have hBridge1 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt2 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge6 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge8 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E2LogH2 = N3.frac (4099550715530680717488491817609995314720320027383705910741171847327904) (20488790870443738468382384299045511438180855426947111908925643684051895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E2LogH3 = N3.frac (56977309071659942267741993879344299352527406135) (398651269944302706269002559548993101452054490957) := rfl
  have hInt19 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (398651269944302706269002559548993101452054490957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4097758174088747693676476859809102287636171085389422381785128736810379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44044867326920979841 : Int) * (56977309071659942267741993879344299352527406135 : Int) * (4097758174088747693676476859809102287636171085389422381785128736810379 : Int) = (358508288386604762402991560178605416829788398856705791208622103505 : Int) * 71953382269743785145729 * 398651269944302706269002559548993101452054490957 := rfl
  have hBridge23 : ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH3) = N3.frac (358508288386604762402991560178605416829788398856705791208622103505) (4097758174088747693676476859809102287636171085389422381785128736810379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4097758174088747693676476859809102287636171085389422381785128736810379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20488790870443738468382384299045511438180855426947111908925643684051895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4097758174088747693676476859809102287636171085389422381785128736810379 + (358508288386604762402991560178605416829788398856705791208622103505 : Int) * 5) * (20488790870443738468382384299045511438180855426947111908925643684051895 : Int) = (4099550715530680717488491817609995314720320027383705910741171847327904 : Int) * 5 * 4097758174088747693676476859809102287636171085389422381785128736810379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH3)) = N3.frac (4099550715530680717488491817609995314720320027383705910741171847327904) (20488790870443738468382384299045511438180855426947111908925643684051895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20488790870443738468382384299045511438180855426947111908925643684051895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20488790870443738468382384299045511438180855426947111908925643684051895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4099550715530680717488491817609995314720320027383705910741171847327904 : Int) * 20488790870443738468382384299045511438180855426947111908925643684051895 = (4099550715530680717488491817609995314720320027383705910741171847327904 : Int) * 20488790870443738468382384299045511438180855426947111908925643684051895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH3)) = q11EdgeS004G032082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 2 3 q11EdgeS004G032082E2LogH3 q11EdgeS004G032082E2LogH2 q11EdgeS004G032082E2LogH3_exact hBridge32
theorem q11EdgeS004G032082E2LogH1_exact : hsum (q11EdgeS004G032082E2LogY ^ 2) 1 5 = q11EdgeS004G032082E2LogH1 := by
  have hBridge1 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt2 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge6 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge8 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E2LogH1 = N3.frac (491593164749323808128904497429425166919428883609287148131310716286866119368010244485225318749) (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E2LogH2 = N3.frac (4099550715530680717488491817609995314720320027383705910741171847327904) (20488790870443738468382384299045511438180855426947111908925643684051895) := rfl
  have hInt19 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20488790870443738468382384299045511438180855426947111908925643684051895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44044867326920979841 : Int) * (4099550715530680717488491817609995314720320027383705910741171847327904 : Int) * (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 : Int) = (180564167365532803450407992596283151161850364887337879031085873456989023937770433300783264 : Int) * 71953382269743785145729 * 20488790870443738468382384299045511438180855426947111908925643684051895 := rfl
  have hBridge23 : ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH2) = N3.frac (180564167365532803450407992596283151161850364887337879031085873456989023937770433300783264) (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 + (180564167365532803450407992596283151161850364887337879031085873456989023937770433300783264 : Int) * 3) * (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 : Int) = (491593164749323808128904497429425166919428883609287148131310716286866119368010244485225318749 : Int) * 3 * 1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH2)) = N3.frac (491593164749323808128904497429425166919428883609287148131310716286866119368010244485225318749) (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (491593164749323808128904497429425166919428883609287148131310716286866119368010244485225318749 : Int) * 1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 = (491593164749323808128904497429425166919428883609287148131310716286866119368010244485225318749 : Int) * 1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH2)) = q11EdgeS004G032082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 1 4 q11EdgeS004G032082E2LogH2 q11EdgeS004G032082E2LogH1 q11EdgeS004G032082E2LogH2_exact hBridge32
theorem q11EdgeS004G032082E2LogH0_exact : hsum (q11EdgeS004G032082E2LogY ^ 2) 0 6 = q11EdgeS004G032082E2LogH0 := by
  have hBridge1 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt2 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge6 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge8 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082E2LogH0 = N3.frac (106098048261247888300083759765776483739697631862883357448156359707188238600484665946938088083176493870846948698419604) (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082E2LogH1 = N3.frac (491593164749323808128904497429425166919428883609287148131310716286866119368010244485225318749) (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455) := rfl
  have hInt19 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (44044867326920979841 : Int) * (491593164749323808128904497429425166919428883609287148131310716286866119368010244485225318749 : Int) * (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 : Int) = (21652155720205174571958197940671812496958386209214202533917778109146363574495964255964409426968139236084628338909 : Int) * 71953382269743785145729 * 1474237801745874825976362268310486651304801099733199430756838891240227391032217422155773606455 := rfl
  have hBridge23 : ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH1) = N3.frac (21652155720205174571958197940671812496958386209214202533917778109146363574495964255964409426968139236084628338909) (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 + (21652155720205174571958197940671812496958386209214202533917778109146363574495964255964409426968139236084628338909 : Int) * 1) * (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 : Int) = (106098048261247888300083759765776483739697631862883357448156359707188238600484665946938088083176493870846948698419604 : Int) * 1 * 106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH1)) = N3.frac (106098048261247888300083759765776483739697631862883357448156359707188238600484665946938088083176493870846948698419604) (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106098048261247888300083759765776483739697631862883357448156359707188238600484665946938088083176493870846948698419604 : Int) * 106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 = (106098048261247888300083759765776483739697631862883357448156359707188238600484665946938088083176493870846948698419604 : Int) * 106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082E2LogY ^ 2) * q11EdgeS004G032082E2LogH1)) = q11EdgeS004G032082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 0 5 q11EdgeS004G032082E2LogH1 q11EdgeS004G032082E2LogH0 q11EdgeS004G032082E2LogH1_exact hBridge32
theorem q11EdgeS004G032082E2LogP0_exact : (q11EdgeS004G032082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082E2LogP0 := by
  have hBridge1 : q11EdgeS004G032082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082E2LogP1_exact : (q11EdgeS004G032082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082E2LogP1 := by
  have hBridge1 : q11EdgeS004G032082E2LogP1 = N3.frac (44044867326920979841) (71953382269743785145729) := rfl
  have hBridge2 : q11EdgeS004G032082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt4 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge8 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge10 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (44044867326920979841 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 1 * 71953382269743785145729 := rfl
  have hBridge15 : (q11EdgeS004G032082E2LogP0 * (q11EdgeS004G032082E2LogY ^ 2)) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44044867326920979841 : Int) * 71953382269743785145729 = (44044867326920979841 : Int) * 71953382269743785145729 := rfl
  have hBridge19 : (q11EdgeS004G032082E2LogP0 * (q11EdgeS004G032082E2LogY ^ 2)) = q11EdgeS004G032082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 0 q11EdgeS004G032082E2LogP0 q11EdgeS004G032082E2LogP1 q11EdgeS004G032082E2LogP0_exact hBridge19
theorem q11EdgeS004G032082E2LogP2_exact : (q11EdgeS004G032082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082E2LogP2 := by
  have hBridge1 : q11EdgeS004G032082E2LogP2 = N3.frac (1939950337846071260090379354199528385281) (5177289220055879302194838435701209109766941441) := rfl
  have hBridge2 : q11EdgeS004G032082E2LogP1 = N3.frac (44044867326920979841) (71953382269743785145729) := rfl
  have hBridge3 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt4 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge8 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge10 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge9.trans hBridge8
  have hInt11 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5177289220055879302194838435701209109766941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44044867326920979841 : Int) * (44044867326920979841 : Int) * (5177289220055879302194838435701209109766941441 : Int) = (1939950337846071260090379354199528385281 : Int) * 71953382269743785145729 * 71953382269743785145729 := rfl
  have hBridge15 : (q11EdgeS004G032082E2LogP1 * (q11EdgeS004G032082E2LogY ^ 2)) = N3.frac (1939950337846071260090379354199528385281) (5177289220055879302194838435701209109766941441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5177289220055879302194838435701209109766941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5177289220055879302194838435701209109766941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1939950337846071260090379354199528385281 : Int) * 5177289220055879302194838435701209109766941441 = (1939950337846071260090379354199528385281 : Int) * 5177289220055879302194838435701209109766941441 := rfl
  have hBridge19 : (q11EdgeS004G032082E2LogP1 * (q11EdgeS004G032082E2LogY ^ 2)) = q11EdgeS004G032082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 1 q11EdgeS004G032082E2LogP1 q11EdgeS004G032082E2LogP2 q11EdgeS004G032082E2LogP1_exact hBridge19
theorem q11EdgeS004G032082E2LogP3_exact : (q11EdgeS004G032082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082E2LogP3 := by
  have hBridge1 : q11EdgeS004G032082E2LogP3 = N3.frac (85444855251245740414719768416320495884733020563157082120321) (372523470371704335788770623619009298876015553217220216525920794255489) := rfl
  have hBridge2 : q11EdgeS004G032082E2LogP2 = N3.frac (1939950337846071260090379354199528385281) (5177289220055879302194838435701209109766941441) := rfl
  have hBridge3 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt4 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge8 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge10 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge9.trans hBridge8
  have hInt11 : (5177289220055879302194838435701209109766941441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (372523470371704335788770623619009298876015553217220216525920794255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1939950337846071260090379354199528385281 : Int) * (44044867326920979841 : Int) * (372523470371704335788770623619009298876015553217220216525920794255489 : Int) = (85444855251245740414719768416320495884733020563157082120321 : Int) * 5177289220055879302194838435701209109766941441 * 71953382269743785145729 := rfl
  have hBridge15 : (q11EdgeS004G032082E2LogP2 * (q11EdgeS004G032082E2LogY ^ 2)) = N3.frac (85444855251245740414719768416320495884733020563157082120321) (372523470371704335788770623619009298876015553217220216525920794255489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372523470371704335788770623619009298876015553217220216525920794255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (372523470371704335788770623619009298876015553217220216525920794255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85444855251245740414719768416320495884733020563157082120321 : Int) * 372523470371704335788770623619009298876015553217220216525920794255489 = (85444855251245740414719768416320495884733020563157082120321 : Int) * 372523470371704335788770623619009298876015553217220216525920794255489 := rfl
  have hBridge19 : (q11EdgeS004G032082E2LogP2 * (q11EdgeS004G032082E2LogY ^ 2)) = q11EdgeS004G032082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 2 q11EdgeS004G032082E2LogP2 q11EdgeS004G032082E2LogP3 q11EdgeS004G032082E2LogP2_exact hBridge19
theorem q11EdgeS004G032082E2LogP4_exact : (q11EdgeS004G032082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082E2LogP4 := by
  have hBridge1 : q11EdgeS004G032082E2LogP4 = N3.frac (3763407313309086021992528734425357260713214551740446057292531353480843177448961) (26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481) := rfl
  have hBridge2 : q11EdgeS004G032082E2LogP3 = N3.frac (85444855251245740414719768416320495884733020563157082120321) (372523470371704335788770623619009298876015553217220216525920794255489) := rfl
  have hBridge3 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt4 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge8 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge10 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge9.trans hBridge8
  have hInt11 : (372523470371704335788770623619009298876015553217220216525920794255489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85444855251245740414719768416320495884733020563157082120321 : Int) * (44044867326920979841 : Int) * (26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481 : Int) = (3763407313309086021992528734425357260713214551740446057292531353480843177448961 : Int) * 372523470371704335788770623619009298876015553217220216525920794255489 * 71953382269743785145729 := rfl
  have hBridge15 : (q11EdgeS004G032082E2LogP3 * (q11EdgeS004G032082E2LogY ^ 2)) = N3.frac (3763407313309086021992528734425357260713214551740446057292531353480843177448961) (26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3763407313309086021992528734425357260713214551740446057292531353480843177448961 : Int) * 26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481 = (3763407313309086021992528734425357260713214551740446057292531353480843177448961 : Int) * 26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481 := rfl
  have hBridge19 : (q11EdgeS004G032082E2LogP3 * (q11EdgeS004G032082E2LogY ^ 2)) = q11EdgeS004G032082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 3 q11EdgeS004G032082E2LogP3 q11EdgeS004G032082E2LogP4 q11EdgeS004G032082E2LogP3_exact hBridge19
theorem q11EdgeS004G032082E2LogP5_exact : (q11EdgeS004G032082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082E2LogP5 := by
  have hBridge1 : q11EdgeS004G032082E2LogP5 = N3.frac (165758775811862830138011685499397551015283323822720360865970140517873298449768064127661164887395201) (1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649) := rfl
  have hBridge2 : q11EdgeS004G032082E2LogP4 = N3.frac (3763407313309086021992528734425357260713214551740446057292531353480843177448961) (26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481) := rfl
  have hBridge3 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt4 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge8 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge10 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge9.trans hBridge8
  have hInt11 : (26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3763407313309086021992528734425357260713214551740446057292531353480843177448961 : Int) * (44044867326920979841 : Int) * (1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649 : Int) = (165758775811862830138011685499397551015283323822720360865970140517873298449768064127661164887395201 : Int) * 26804323668106815017752041242008848205541838176967262377397070749822316200585771311923156481 * 71953382269743785145729 := rfl
  have hBridge15 : (q11EdgeS004G032082E2LogP4 * (q11EdgeS004G032082E2LogY ^ 2)) = N3.frac (165758775811862830138011685499397551015283323822720360865970140517873298449768064127661164887395201) (1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165758775811862830138011685499397551015283323822720360865970140517873298449768064127661164887395201 : Int) * 1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649 = (165758775811862830138011685499397551015283323822720360865970140517873298449768064127661164887395201 : Int) * 1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649 := rfl
  have hBridge19 : (q11EdgeS004G032082E2LogP4 * (q11EdgeS004G032082E2LogY ^ 2)) = q11EdgeS004G032082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 4 q11EdgeS004G032082E2LogP4 q11EdgeS004G032082E2LogP5 q11EdgeS004G032082E2LogP4_exact hBridge19
theorem q11EdgeS004G032082E2LogP6_exact : (q11EdgeS004G032082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082E2LogP6 := by
  have hBridge1 : q11EdgeS004G032082E2LogP6 = N3.frac (7300823288906336781331163032472919197564847758201858462884697817525110164222934468039108872335102541113970541121143041) (138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121) := rfl
  have hBridge2 : q11EdgeS004G032082E2LogP5 = N3.frac (165758775811862830138011685499397551015283323822720360865970140517873298449768064127661164887395201) (1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649) := rfl
  have hBridge3 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hInt4 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge8 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge10 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge9.trans hBridge8
  have hInt11 : (1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165758775811862830138011685499397551015283323822720360865970140517873298449768064127661164887395201 : Int) * (44044867326920979841 : Int) * (138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121 : Int) = (7300823288906336781331163032472919197564847758201858462884697817525110164222934468039108872335102541113970541121143041 : Int) * 1928661747373230602282032755778832944130921335939529877193135307801438040671093999685129521340900467847470255819649 * 71953382269743785145729 := rfl
  have hBridge15 : (q11EdgeS004G032082E2LogP5 * (q11EdgeS004G032082E2LogY ^ 2)) = N3.frac (7300823288906336781331163032472919197564847758201858462884697817525110164222934468039108872335102541113970541121143041) (138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7300823288906336781331163032472919197564847758201858462884697817525110164222934468039108872335102541113970541121143041 : Int) * 138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121 = (7300823288906336781331163032472919197564847758201858462884697817525110164222934468039108872335102541113970541121143041 : Int) * 138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121 := rfl
  have hBridge19 : (q11EdgeS004G032082E2LogP5 * (q11EdgeS004G032082E2LogY ^ 2)) = q11EdgeS004G032082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2LogY ^ 2) 5 q11EdgeS004G032082E2LogP5 q11EdgeS004G032082E2LogP6 q11EdgeS004G032082E2LogP5_exact hBridge19
def q11EdgeS004G032082E2LogPositive : QI := ⟨((-54417740725 : Rat) / 1099511627776), ((-27208870361 : Rat) / 549755813888)⟩
theorem q11EdgeS004G032082E2LogPositive_exact : logPos q11EdgeS004G032082E2LogArgument q11EdgeS004G032082E2LogK = q11EdgeS004G032082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082E2LogArgument q11EdgeS004G032082E2LogK q11EdgeS004G032082E2LogDown q11EdgeS004G032082E2LogUp q11EdgeS004G032082E2LogY q11EdgeS004G032082E2LogH0 q11EdgeS004G032082E2LogP6 q11EdgeS004G032082E2LogPositive
    q11EdgeS004G032082E2LogDown_exact q11EdgeS004G032082E2LogUp_exact q11EdgeS004G032082E2LogY_exact q11EdgeS004G032082E2LogH0_exact q11EdgeS004G032082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E2LogDown = N3.frac (130802322751) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G032082E2LogUp = N3.frac (1046418582009) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082E2LogY = N3.frac (-6636630721) (268241276223) := rfl
  have hBridge7 : q11EdgeS004G032082E2LogH0 = N3.frac (106098048261247888300083759765776483739697631862883357448156359707188238600484665946938088083176493870846948698419604) (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695) := rfl
  have hBridge8 : q11EdgeS004G032082E2LogP6 = N3.frac (7300823288906336781331163032472919197564847758201858462884697817525110164222934468039108872335102541113970541121143041) (138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (130802322751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130802322750 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (268241276223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268241276222 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6636630721 : Int) * 1 < (0 : Int) * 268241276223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636630720 rfl
  have hBridge16 : q11EdgeS004G032082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G032082E2LogY) = N3.frac (6636630721) (268241276223) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6636630721) (268241276223))
  have hInt18 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6636630721 : Int) * (106098048261247888300083759765776483739697631862883357448156359707188238600484665946938088083176493870846948698419604 : Int) * (28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985 : Int) = (-704133566528738369288712346934735976406234270872160149680058661644252028825854579512871871257813122488331066021042508055054484 : Int) * 268241276223 * 106076396105527683125511801567835811927200673476674143245622441929079092236910169982682123673749525731610864070080695 := rfl
  have hBridge22 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0) = N3.frac (-704133566528738369288712346934735976406234270872160149680058661644252028825854579512871871257813122488331066021042508055054484) (28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-704133566528738369288712346934735976406234270872160149680058661644252028825854579512871871257813122488331066021042508055054484 : Int) * (28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985 : Int) = (-1408267133057476738577424693869471952812468541744320299360117323288504057651709159025743742515626244976662132042085016110108968 : Int) * 1 * 28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0)) = N3.frac (-1408267133057476738577424693869471952812468541744320299360117323288504057651709159025743742515626244976662132042085016110108968) (28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37224844044912842438038527746541040217260084967817460551428108014225497876713542837464709190530888674831825488715336890514226097176460854498676689983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6636630721 : Int) * (7300823288906336781331163032472919197564847758201858462884697817525110164222934468039108872335102541113970541121143041 : Int) * (37224844044912842438038527746541040217260084967817460551428108014225497876713542837464709190530888674831825488715336890514226097176460854498676689983 : Int) = (48452868127748053174554655855969296147109537021770433594074423816588798304791281983358142571602808531042142455493571688535962561 : Int) * 268241276223 * 138773735977778078102320152733405749820958213596269124962931108139717694906717103721452603963332466368854752571564441361572391541806629121 := rfl
  have hBridge32 : ((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) = N3.frac (48452868127748053174554655855969296147109537021770433594074423816588798304791281983358142571602808531042142455493571688535962561) (37224844044912842438038527746541040217260084967817460551428108014225497876713542837464709190530888674831825488715336890514226097176460854498676689983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (268241276223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6636630721 : Int) * (-6636630721 : Int) * (71953382269743785145729 : Int) = (44044867326920979841 : Int) * 268241276223 * 268241276223 := rfl
  have hBridge37 : (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) = N3.frac (44044867326920979841) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G032082E2LogY ^ 2) = (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogY) := pow_two q11EdgeS004G032082E2LogY
  have hBridge39 : (q11EdgeS004G032082E2LogY ^ 2) = N3.frac (44044867326920979841) (71953382269743785145729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 71953382269743785145729 - (44044867326920979841 : Int) * 1) * (71953382269743785145729 : Int) = (71909337402416864165888 : Int) * 1 * 71953382269743785145729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2)) = N3.frac (71909337402416864165888) (71953382269743785145729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (37224844044912842438038527746541040217260084967817460551428108014225497876713542837464709190530888674831825488715336890514226097176460854498676689983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71953382269743785145729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37202057578655050649976439277069335406987727823855169708060597738767224249432801923808821228365377097804348670482641381074753709878662994488329240576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (71909337402416864165888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (48452868127748053174554655855969296147109537021770433594074423816588798304791281983358142571602808531042142455493571688535962561 : Int) * 71953382269743785145729 * (37202057578655050649976439277069335406987727823855169708060597738767224249432801923808821228365377097804348670482641381074753709878662994488329240576 : Int) = (48452868127748053174554655855969296147109537021770433594074423816588798304791281983358142571602808531042142455493571688535962561 : Int) * 37224844044912842438038527746541040217260084967817460551428108014225497876713542837464709190530888674831825488715336890514226097176460854498676689983 * (71909337402416864165888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2))) = N3.frac (48452868127748053174554655855969296147109537021770433594074423816588798304791281983358142571602808531042142455493571688535962561) (37202057578655050649976439277069335406987727823855169708060597738767224249432801923808821228365377097804348670482641381074753709878662994488329240576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37202057578655050649976439277069335406987727823855169708060597738767224249432801923808821228365377097804348670482641381074753709878662994488329240576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18601028789327525324988219638534667703493863911927584854030298869383612124716400961904410614182688548902174335241320690537376854939331497244164620288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (48452868127748053174554655855969296147109537021770433594074423816588798304791281983358142571602808531042142455493571688535962561 : Int) * (18601028789327525324988219638534667703493863911927584854030298869383612124716400961904410614182688548902174335241320690537376854939331497244164620288 : Int) = (48452868127748053174554655855969296147109537021770433594074423816588798304791281983358142571602808531042142455493571688535962561 : Int) * 1 * 37202057578655050649976439277069335406987727823855169708060597738767224249432801923808821228365377097804348670482641381074753709878662994488329240576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2)))) = N3.frac (48452868127748053174554655855969296147109537021770433594074423816588798304791281983358142571602808531042142455493571688535962561) (18601028789327525324988219638534667703493863911927584854030298869383612124716400961904410614182688548902174335241320690537376854939331497244164620288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS004G032082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G032082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS004G032082E2LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G032082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1046418582009 : Int) * 137438953472 - (130802322751 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G032082E2LogUp - q11EdgeS004G032082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046418582008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (130802322751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1046418582008 : Int) = (1 : Int) * 1099511627776 * (130802322751 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G032082E2LogUp - q11EdgeS004G032082E2LogDown) / q11EdgeS004G032082E2LogDown) = N3.frac (1) (1046418582008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18601028789327525324988219638534667703493863911927584854030298869383612124716400961904410614182688548902174335241320690537376854939331497244164620288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1408267133057476738577424693869471952812468541744320299360117323288504057651709159025743742515626244976662132042085016110108968 : Int) * 18601028789327525324988219638534667703493863911927584854030298869383612124716400961904410614182688548902174335241320690537376854939331497244164620288 - (48452868127748053174554655855969296147109537021770433594074423816588798304791281983358142571602808531042142455493571688535962561 : Int) * 28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985) * (1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840 : Int) = (-50633778211882189381114943728773873114142833258858026397183428082603579966488740909676465700334128768732556264532716717572593260677718819524532182647 : Int) * 28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985 * 18601028789327525324988219638534667703493863911927584854030298869383612124716400961904410614182688548902174335241320690537376854939331497244164620288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2))))) = N3.frac (-50633778211882189381114943728773873114142833258858026397183428082603579966488740909676465700334128768732556264532716717572593260677718819524532182647) (1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G032082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-50633778211882189381114943728773873114142833258858026397183428082603579966488740909676465700334128768732556264532716717572593260677718819524532182647 : Int) * 1 + (0 : Int) * 1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840) * (1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840 : Int) = (-50633778211882189381114943728773873114142833258858026397183428082603579966488740909676465700334128768732556264532716717572593260677718819524532182647 : Int) * 1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840 * 1 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2))))) + ((q11EdgeS004G032082E2LogK : Rat) * L2.lo)) = N3.frac (-50633778211882189381114943728773873114142833258858026397183428082603579966488740909676465700334128768732556264532716717572593260677718819524532182647) (1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18601028789327525324988219638534667703493863911927584854030298869383612124716400961904410614182688548902174335241320690537376854939331497244164620288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1408267133057476738577424693869471952812468541744320299360117323288504057651709159025743742515626244976662132042085016110108968 : Int) * 18601028789327525324988219638534667703493863911927584854030298869383612124716400961904410614182688548902174335241320690537376854939331497244164620288 + (48452868127748053174554655855969296147109537021770433594074423816588798304791281983358142571602808531042142455493571688535962561 : Int) * 28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985) * (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 : Int) = (-16877926070627396458595042744907195754980607038233801273667126336736277423713518096617232628935695916854386860552135926385985863524475311261858766979 : Int) * 28454067868483212706443627142604210499475713821208178605710879181065881756735115862362518662774494065888275951770221737394814985 * 18601028789327525324988219638534667703493863911927584854030298869383612124716400961904410614182688548902174335241320690537376854939331497244164620288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2))))) = N3.frac (-16877926070627396458595042744907195754980607038233801273667126336736277423713518096617232628935695916854386860552135926385985863524475311261858766979) (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046418582008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16877926070627396458595042744907195754980607038233801273667126336736277423713518096617232628935695916854386860552135926385985863524475311261858766979 : Int) * 1046418582008 + (1 : Int) * 341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280) * (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 : Int) = (-16877926070301505016106243204376030349526999005254739897644874821218263810609290831106351694632714970313570581522972687978848861741064562993736818819 : Int) * 341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 * 1046418582008 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2))))) + ((q11EdgeS004G032082E2LogUp - q11EdgeS004G032082E2LogDown) / q11EdgeS004G032082E2LogDown)) = N3.frac (-16877926070301505016106243204376030349526999005254739897644874821218263810609290831106351694632714970313570581522972687978848861741064562993736818819) (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G032082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16877926070301505016106243204376030349526999005254739897644874821218263810609290831106351694632714970313570581522972687978848861741064562993736818819 : Int) * 1 + (0 : Int) * 341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280) * (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 : Int) = (-16877926070301505016106243204376030349526999005254739897644874821218263810609290831106351694632714970313570581522972687978848861741064562993736818819 : Int) * 341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 * 1 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2))))) + ((q11EdgeS004G032082E2LogUp - q11EdgeS004G032082E2LogDown) / q11EdgeS004G032082E2LogDown)) + ((q11EdgeS004G032082E2LogK : Rat) * L2.hi)) = N3.frac (-16877926070301505016106243204376030349526999005254739897644874821218263810609290831106351694632714970313570581522972687978848861741064562993736818819) (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-54417740725 : Int) * 1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840 ≤ (-50633778211882189381114943728773873114142833258858026397183428082603579966488740909676465700334128768732556264532716717572593260677718819524532182647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978176942087022685319497854350545620912485741063249921505499687094071894727921255316225678471251759193254666287521724260420124012397577425674125180928 rfl
  have hInt115 : (-50633778211882189381114943728773873114142833258858026397183428082603579966488740909676465700334128768732556264532716717572593260677718819524532182647 : Int) * 1099511627776 < ((-54417740725 : Int)+1) * 1023056583413013892874352080119406723692162515156017166971666437816098666859402052904742583780047870189619588438272637979555727021663232348429054115840 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44879641325991207554854225768861102779676774092767245466166750722026772131480797588516905308796110996364922150750913719135603009265654922754928934911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2))))) + ((q11EdgeS004G032082E2LogK : Rat) * L2.lo))) = N3.frac (-54417740725) 1099511627776 := root129_rdn_cert (-54417740725 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-54417740722 : Int)-1) * 341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 < (-16877926070301505016106243204376030349526999005254739897644874821218263810609290831106351694632714970313570581522972687978848861741064562993736818819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2342690782858341184905280815391431051928186134706489977702977063350596536000333661564234030642362645639025220887783166608926972619226392683029200895 rfl
  have hInt119 : (-16877926070301505016106243204376030349526999005254739897644874821218263810609290831106351694632714970313570581522972687978848861741064562993736818819 : Int) * 1099511627776 ≤ (-54417740722 : Int) * 341018861137671297624784026706468907897387505052005722323888812605366222286467350968247527926682623396539862812757545993185242340554410782809684705280 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 338676170354812956439878745891077476845459318917299232346185835542015625750467017306683293896040260750900837591869762826576315367935184390126655504384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2))))) + ((q11EdgeS004G032082E2LogUp - q11EdgeS004G032082E2LogDown) / q11EdgeS004G032082E2LogDown)) + ((q11EdgeS004G032082E2LogK : Rat) * L2.hi))) = N3.frac (-54417740722) 1099511627776 := root129_rup_cert (-54417740722 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G032082E2LogPositive.lo = N3.frac (-54417740725) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G032082E2LogPositive.hi = N3.frac (-27208870361) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-54417740725 : Int) * 1099511627776 = (-54417740725 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2))))) + ((q11EdgeS004G032082E2LogK : Rat) * L2.lo))) = q11EdgeS004G032082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-54417740722 : Int) * 549755813888 = (-27208870361 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G032082E2LogY * q11EdgeS004G032082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082E2LogY) * q11EdgeS004G032082E2LogP6) / ((1 : Rat) - (q11EdgeS004G032082E2LogY ^ 2))))) + ((q11EdgeS004G032082E2LogUp - q11EdgeS004G032082E2LogDown) / q11EdgeS004G032082E2LogDown)) + ((q11EdgeS004G032082E2LogK : Rat) * L2.hi))) = q11EdgeS004G032082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G032082E2LogValue : QI := ⟨((-54417740725 : Rat) / 1099511627776), ((-27208870361 : Rat) / 549755813888)⟩
theorem q11EdgeS004G032082E2LogValue_exact : logI q11EdgeS004G032082E2LogArgument = q11EdgeS004G032082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082E2LogArgument q11EdgeS004G032082E2LogK q11EdgeS004G032082E2LogPositive q11EdgeS004G032082E2LogValue q11EdgeS004G032082E2LogK_exact q11EdgeS004G032082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E2LogArgument = N3.frac (155677553008144531577749076932469302095761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (155677553008144531577749076932469302095761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155677553008144531577749076932469302095760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082E2LogPositive.lo = N3.frac (-54417740725) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G032082E2LogPositive.hi = N3.frac (-27208870361) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G032082E2LogValue.lo = N3.frac (-54417740725) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G032082E2LogValue.hi = N3.frac (-27208870361) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-54417740725 : Int) * 1099511627776 = (-54417740725 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G032082E2LogPositive.lo = q11EdgeS004G032082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-27208870361 : Int) * 549755813888 = (-27208870361 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G032082E2LogPositive.hi = q11EdgeS004G032082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082E2AtanMagnitude : Rat := ((70701579225297305431 : Rat) / 388173723612500000000)
def q11EdgeS004G032082E2AtanReduced : Rat := ((70701579225297305431 : Rat) / 388173723612500000000)
def q11EdgeS004G032082E2AtanRatio : Rat := ((-6198082747724163428 : Rat) / 95493910216193959143)
def q11EdgeS004G032082E2AtanDown : Rat := ((-71364383715 : Rat) / 1099511627776)
def q11EdgeS004G032082E2AtanUp : Rat := ((-35682191857 : Rat) / 549755813888)
def q11EdgeS004G032082E2AtanIndex : Nat := 1
theorem q11EdgeS004G032082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082E2AtanArgument = q11EdgeS004G032082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082E2AtanArgument = N3.frac (-70701579225297305431) (388173723612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-70701579225297305431 : Int) * 1 < (0 : Int) * 388173723612500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70701579225297305430 rfl
  have hBridge6 : q11EdgeS004G032082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G032082E2AtanArgument) = N3.frac (70701579225297305431) (388173723612500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-70701579225297305431) (388173723612500000000))
  have hBridge8 : q11EdgeS004G032082E2AtanMagnitude = N3.frac (70701579225297305431) (388173723612500000000) := rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70701579225297305431 : Int) * 388173723612500000000 = (70701579225297305431 : Int) * 388173723612500000000 := rfl
  have hBridge12 : (-q11EdgeS004G032082E2AtanArgument) = q11EdgeS004G032082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G032082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082E2AtanMagnitude = q11EdgeS004G032082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G032082E2AtanMagnitude = N3.frac (70701579225297305431) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (70701579225297305431 : Int) * 1 ≤ (1 : Int) * 388173723612500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317472144387202694569 rfl
  have hBridge6 : q11EdgeS004G032082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082E2AtanReduced = N3.frac (70701579225297305431) (388173723612500000000) := rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (70701579225297305431 : Int) * 388173723612500000000 = (70701579225297305431 : Int) * 388173723612500000000 := rfl
  have hBridge11 : q11EdgeS004G032082E2AtanMagnitude = q11EdgeS004G032082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082E2AtanIndex_exact : atIdx q11EdgeS004G032082E2AtanReduced = q11EdgeS004G032082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G032082E2AtanReduced = N3.frac (70701579225297305431) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt12 : (1 : Int) * 388173723612500000000 ≤ (70701579225297305431 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177438910189878443448 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (70701579225297305431 : Int) * 8 < (3 : Int) * 388173723612500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598908537035121556551 rfl
  have hBridge25 : q11EdgeS004G032082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G032082E2AtanIndex]
theorem q11EdgeS004G032082E2AtanRatio_exact : (q11EdgeS004G032082E2AtanReduced - (q11EdgeS004G032082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082E2AtanReduced * ((q11EdgeS004G032082E2AtanIndex : Rat) / 4)) = q11EdgeS004G032082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G032082E2AtanReduced = N3.frac (70701579225297305431) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G032082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G032082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G032082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((70701579225297305431 : Int) * 4 - (1 : Int) * 388173723612500000000) * (388173723612500000000 : Int) = (-26341851677827694569 : Int) * 388173723612500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082E2AtanReduced - ((q11EdgeS004G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-26341851677827694569) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1552694894450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70701579225297305431 : Int) * (1 : Int) * (1552694894450000000000 : Int) = (70701579225297305431 : Int) * 388173723612500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082E2AtanReduced * ((q11EdgeS004G032082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (70701579225297305431) (1552694894450000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1552694894450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1552694894450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1552694894450000000000 + (70701579225297305431 : Int) * 1) * (1552694894450000000000 : Int) = (1623396473675297305431 : Int) * 1 * 1552694894450000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082E2AtanReduced * ((q11EdgeS004G032082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1623396473675297305431) (1552694894450000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1552694894450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95493910216193959143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1623396473675297305431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-26341851677827694569 : Int) * 1552694894450000000000 * (95493910216193959143 : Int) = (-6198082747724163428 : Int) * 388173723612500000000 * (1623396473675297305431 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082E2AtanReduced - ((q11EdgeS004G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082E2AtanReduced * ((q11EdgeS004G032082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6198082747724163428) (95493910216193959143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082E2AtanRatio = N3.frac (-6198082747724163428) (95493910216193959143) := rfl
  have hInt35 : (95493910216193959143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (95493910216193959143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6198082747724163428 : Int) * 95493910216193959143 = (-6198082747724163428 : Int) * 95493910216193959143 := rfl
  have hBridge38 : ((q11EdgeS004G032082E2AtanReduced - ((q11EdgeS004G032082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082E2AtanReduced * ((q11EdgeS004G032082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082E2AtanDown_exact : rdn q11EdgeS004G032082E2AtanRatio = q11EdgeS004G032082E2AtanDown := by
  have hBridge1 : q11EdgeS004G032082E2AtanRatio = N3.frac (-6198082747724163428) (95493910216193959143) := rfl
  have hInt2 : 0 < (95493910216193959143 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-71364383715 : Int) * 95493910216193959143 ≤ (-6198082747724163428 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73686616977956380117 rfl
  have hInt4 : (-6198082747724163428 : Int) * 1099511627776 < ((-71364383715 : Int)+1) * 95493910216193959143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21807293238237579025 rfl
  have hBridge5 : (rdn q11EdgeS004G032082E2AtanRatio) = N3.frac (-71364383715) 1099511627776 := root129_rdn_cert (-71364383715 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71364383715 : Int) * 1099511627776 = (-71364383715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082E2AtanRatio) = q11EdgeS004G032082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082E2AtanUp_exact : rup q11EdgeS004G032082E2AtanRatio = q11EdgeS004G032082E2AtanUp := by
  have hBridge1 : q11EdgeS004G032082E2AtanRatio = N3.frac (-6198082747724163428) (95493910216193959143) := rfl
  have hInt2 : 0 < (95493910216193959143 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-71364383714 : Int)-1) * 95493910216193959143 < (-6198082747724163428 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73686616977956380116 rfl
  have hInt4 : (-6198082747724163428 : Int) * 1099511627776 ≤ (-71364383714 : Int) * 95493910216193959143 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21807293238237579026 rfl
  have hBridge5 : (rup q11EdgeS004G032082E2AtanRatio) = N3.frac (-71364383714) 1099511627776 := root129_rup_cert (-71364383714 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082E2AtanUp = N3.frac (-35682191857) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71364383714 : Int) * 549755813888 = (-35682191857 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082E2AtanRatio) = q11EdgeS004G032082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082E2AtanH0 : Rat := ((198554734138859503147310199333155946366951052045153191703679954538085361887183210051574163267224768662771042097318361014177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G032082E2AtanH1 : Rat := ((164056525704428068130500589265276603423510219618957613786417635849648749126572948041447135559336757 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G032082E2AtanH2 : Rat := ((135639182215799714592775524492588856771117460162657680919540856890553817877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G032082E2AtanH3 : Rat := ((16024023800409171560229693640584718335757455760311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G032082E2AtanH4 : Rat := ((13252348138393725106956911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G032082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082E2AtanP1 : Rat := ((5092875263021757201225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G032082E2AtanP2 : Rat := ((25937378444698932592822304970155145141500625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G032082E2AtanP3 : Rat := ((132095833068640932046559460548109837843227150873852085196588265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G032082E2AtanP4 : Rat := ((672747600583532819470245070879901559810785503310767331343618704406143748953676875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G032082E2AtanP5 : Rat := ((3426219613269115766348187737006538017742662856455406176469285521111357966039701355244308555590878078603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G032082E2AtanP6 : Rat := ((17449309114098251197884911002486804743838791388183297714793070472172649358696387908931446863032998945248794144527102431445556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G032082E2AtanH6_exact : hsum (-q11EdgeS004G032082E2AtanDown ^ 2) 6 0 = q11EdgeS004G032082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge8 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (-5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082E2AtanH5_exact : hsum (-q11EdgeS004G032082E2AtanDown ^ 2) 5 1 = q11EdgeS004G032082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge8 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (-5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5092875263021757201225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH6)) = q11EdgeS004G032082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E2AtanDown ^ 2) 5 0 q11EdgeS004G032082E2AtanH6 q11EdgeS004G032082E2AtanH5 q11EdgeS004G032082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_24d8b92f4e6d77ab : q11EdgeS004G032082E2AtanH4 = N3.frac (13252348138393725106956911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanH4_exact : hsum (-q11EdgeS004G032082E2AtanDown ^ 2) 4 2 = q11EdgeS004G032082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge8 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (-5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E2AtanH4 = N3.frac (13252348138393725106956911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24d8b92f4e6d77ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5092875263021757201225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5092875263021757201225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH5) = N3.frac (-5092875263021757201225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5092875263021757201225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13252348138393725106956911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH5)) = N3.frac (13252348138393725106956911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13252348138393725106956911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13252348138393725106956911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH5)) = q11EdgeS004G032082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E2AtanDown ^ 2) 4 1 q11EdgeS004G032082E2AtanH5 q11EdgeS004G032082E2AtanH4 q11EdgeS004G032082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aff80c28636636f1 : q11EdgeS004G032082E2AtanH3 = N3.frac (16024023800409171560229693640584718335757455760311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanH3_exact : hsum (-q11EdgeS004G032082E2AtanDown ^ 2) 3 3 = q11EdgeS004G032082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge8 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (-5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E2AtanH3 = N3.frac (16024023800409171560229693640584718335757455760311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aff80c28636636f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E2AtanH4 = N3.frac (13252348138393725106956911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24d8b92f4e6d77ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5092875263021757201225 : Int) * (13252348138393725106956911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7499172890108648572977074184913554351114601775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH4) = N3.frac (-7499172890108648572977074184913554351114601775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7499172890108648572977074184913554351114601775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16024023800409171560229693640584718335757455760311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH4)) = N3.frac (16024023800409171560229693640584718335757455760311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16024023800409171560229693640584718335757455760311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16024023800409171560229693640584718335757455760311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH4)) = q11EdgeS004G032082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E2AtanDown ^ 2) 3 2 q11EdgeS004G032082E2AtanH4 q11EdgeS004G032082E2AtanH3 q11EdgeS004G032082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0590461e759023cf : q11EdgeS004G032082E2AtanH2 = N3.frac (135639182215799714592775524492588856771117460162657680919540856890553817877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanH2_exact : hsum (-q11EdgeS004G032082E2AtanDown ^ 2) 2 4 = q11EdgeS004G032082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge8 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (-5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E2AtanH2 = N3.frac (135639182215799714592775524492588856771117460162657680919540856890553817877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0590461e759023cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E2AtanH3 = N3.frac (16024023800409171560229693640584718335757455760311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aff80c28636636f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5092875263021757201225 : Int) * (16024023800409171560229693640584718335757455760311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-81608354427175757027676612923173789519759979352995771164564121795580975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH3) = N3.frac (-81608354427175757027676612923173789519759979352995771164564121795580975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-81608354427175757027676612923173789519759979352995771164564121795580975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135639182215799714592775524492588856771117460162657680919540856890553817877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH3)) = N3.frac (135639182215799714592775524492588856771117460162657680919540856890553817877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135639182215799714592775524492588856771117460162657680919540856890553817877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135639182215799714592775524492588856771117460162657680919540856890553817877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH3)) = q11EdgeS004G032082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E2AtanDown ^ 2) 2 3 q11EdgeS004G032082E2AtanH3 q11EdgeS004G032082E2AtanH2 q11EdgeS004G032082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_130f6de69d862e2e : q11EdgeS004G032082E2AtanH1 = N3.frac (164056525704428068130500589265276603423510219618957613786417635849648749126572948041447135559336757) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanH1_exact : hsum (-q11EdgeS004G032082E2AtanDown ^ 2) 1 5 = q11EdgeS004G032082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge8 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (-5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E2AtanH1 = N3.frac (164056525704428068130500589265276603423510219618957613786417635849648749126572948041447135559336757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_130f6de69d862e2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E2AtanH2 = N3.frac (135639182215799714592775524492588856771117460162657680919540856890553817877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0590461e759023cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5092875263021757201225 : Int) * (135639182215799714592775524492588856771117460162657680919540856890553817877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-138158687160669404638694036592969800299342867501549833168189317554056586178791436773648378259865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH2) = N3.frac (-138158687160669404638694036592969800299342867501549833168189317554056586178791436773648378259865) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-138158687160669404638694036592969800299342867501549833168189317554056586178791436773648378259865 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164056525704428068130500589265276603423510219618957613786417635849648749126572948041447135559336757 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH2)) = N3.frac (164056525704428068130500589265276603423510219618957613786417635849648749126572948041447135559336757) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164056525704428068130500589265276603423510219618957613786417635849648749126572948041447135559336757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164056525704428068130500589265276603423510219618957613786417635849648749126572948041447135559336757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH2)) = q11EdgeS004G032082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E2AtanDown ^ 2) 1 4 q11EdgeS004G032082E2AtanH2 q11EdgeS004G032082E2AtanH1 q11EdgeS004G032082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_64b917b22f263bf2 : q11EdgeS004G032082E2AtanH0 = N3.frac (198554734138859503147310199333155946366951052045153191703679954538085361887183210051574163267224768662771042097318361014177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanH0_exact : hsum (-q11EdgeS004G032082E2AtanDown ^ 2) 0 6 = q11EdgeS004G032082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge8 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (-5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082E2AtanH0 = N3.frac (198554734138859503147310199333155946366951052045153191703679954538085361887183210051574163267224768662771042097318361014177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64b917b22f263bf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082E2AtanH1 = N3.frac (164056525704428068130500589265276603423510219618957613786417635849648749126572948041447135559336757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_130f6de69d862e2e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5092875263021757201225 : Int) * (164056525704428068130500589265276603423510219618957613786417635849648749126572948041447135559336757 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-278506473832458256195576911075967956436294002697018784280815915544505008113561934908528935345844357793502144583195975775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH1) = N3.frac (-278506473832458256195576911075967956436294002697018784280815915544505008113561934908528935345844357793502144583195975775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-278506473832458256195576911075967956436294002697018784280815915544505008113561934908528935345844357793502144583195975775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198554734138859503147310199333155946366951052045153191703679954538085361887183210051574163267224768662771042097318361014177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH1)) = N3.frac (198554734138859503147310199333155946366951052045153191703679954538085361887183210051574163267224768662771042097318361014177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198554734138859503147310199333155946366951052045153191703679954538085361887183210051574163267224768662771042097318361014177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198554734138859503147310199333155946366951052045153191703679954538085361887183210051574163267224768662771042097318361014177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082E2AtanDown ^ 2)) * q11EdgeS004G032082E2AtanH1)) = q11EdgeS004G032082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082E2AtanDown ^ 2) 0 5 q11EdgeS004G032082E2AtanH1 q11EdgeS004G032082E2AtanH0 q11EdgeS004G032082E2AtanH1_exact hBridge33
theorem q11EdgeS004G032082E2AtanP0_exact : (q11EdgeS004G032082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G032082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_059fb30489487542 : q11EdgeS004G032082E2AtanP1 = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanP1_exact : (q11EdgeS004G032082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G032082E2AtanP1 = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_059fb30489487542
  have hBridge2 : q11EdgeS004G032082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge10 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5092875263021757201225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E2AtanP0 * (q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5092875263021757201225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5092875263021757201225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E2AtanP0 * (q11EdgeS004G032082E2AtanDown ^ 2)) = q11EdgeS004G032082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2AtanDown ^ 2) 0 q11EdgeS004G032082E2AtanP0 q11EdgeS004G032082E2AtanP1 q11EdgeS004G032082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_105af0bef5c9afdc : q11EdgeS004G032082E2AtanP2 = N3.frac (25937378444698932592822304970155145141500625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanP2_exact : (q11EdgeS004G032082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G032082E2AtanP2 = N3.frac (25937378444698932592822304970155145141500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_105af0bef5c9afdc
  have hBridge2 : q11EdgeS004G032082E2AtanP1 = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_059fb30489487542
  have hBridge3 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge10 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5092875263021757201225 : Int) * (5092875263021757201225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25937378444698932592822304970155145141500625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E2AtanP1 * (q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (25937378444698932592822304970155145141500625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25937378444698932592822304970155145141500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25937378444698932592822304970155145141500625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E2AtanP1 * (q11EdgeS004G032082E2AtanDown ^ 2)) = q11EdgeS004G032082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2AtanDown ^ 2) 1 q11EdgeS004G032082E2AtanP1 q11EdgeS004G032082E2AtanP2 q11EdgeS004G032082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8bbfcb562fe4055 : q11EdgeS004G032082E2AtanP3 = N3.frac (132095833068640932046559460548109837843227150873852085196588265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanP3_exact : (q11EdgeS004G032082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G032082E2AtanP3 = N3.frac (132095833068640932046559460548109837843227150873852085196588265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8bbfcb562fe4055
  have hBridge2 : q11EdgeS004G032082E2AtanP2 = N3.frac (25937378444698932592822304970155145141500625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_105af0bef5c9afdc
  have hBridge3 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge10 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25937378444698932592822304970155145141500625 : Int) * (5092875263021757201225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (132095833068640932046559460548109837843227150873852085196588265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E2AtanP2 * (q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (132095833068640932046559460548109837843227150873852085196588265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132095833068640932046559460548109837843227150873852085196588265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (132095833068640932046559460548109837843227150873852085196588265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E2AtanP2 * (q11EdgeS004G032082E2AtanDown ^ 2)) = q11EdgeS004G032082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2AtanDown ^ 2) 2 q11EdgeS004G032082E2AtanP2 q11EdgeS004G032082E2AtanP3 q11EdgeS004G032082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_94019425c16942e9 : q11EdgeS004G032082E2AtanP4 = N3.frac (672747600583532819470245070879901559810785503310767331343618704406143748953676875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanP4_exact : (q11EdgeS004G032082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G032082E2AtanP4 = N3.frac (672747600583532819470245070879901559810785503310767331343618704406143748953676875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_94019425c16942e9
  have hBridge2 : q11EdgeS004G032082E2AtanP3 = N3.frac (132095833068640932046559460548109837843227150873852085196588265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f8bbfcb562fe4055
  have hBridge3 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge10 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132095833068640932046559460548109837843227150873852085196588265625 : Int) * (5092875263021757201225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (672747600583532819470245070879901559810785503310767331343618704406143748953676875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E2AtanP3 * (q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (672747600583532819470245070879901559810785503310767331343618704406143748953676875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (672747600583532819470245070879901559810785503310767331343618704406143748953676875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (672747600583532819470245070879901559810785503310767331343618704406143748953676875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E2AtanP3 * (q11EdgeS004G032082E2AtanDown ^ 2)) = q11EdgeS004G032082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2AtanDown ^ 2) 3 q11EdgeS004G032082E2AtanP3 q11EdgeS004G032082E2AtanP4 q11EdgeS004G032082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f116acc6ea0718ef : q11EdgeS004G032082E2AtanP5 = N3.frac (3426219613269115766348187737006538017742662856455406176469285521111357966039701355244308555590878078603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanP5_exact : (q11EdgeS004G032082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G032082E2AtanP5 = N3.frac (3426219613269115766348187737006538017742662856455406176469285521111357966039701355244308555590878078603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f116acc6ea0718ef
  have hBridge2 : q11EdgeS004G032082E2AtanP4 = N3.frac (672747600583532819470245070879901559810785503310767331343618704406143748953676875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_94019425c16942e9
  have hBridge3 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge10 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (672747600583532819470245070879901559810785503310767331343618704406143748953676875390625 : Int) * (5092875263021757201225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3426219613269115766348187737006538017742662856455406176469285521111357966039701355244308555590878078603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E2AtanP4 * (q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (3426219613269115766348187737006538017742662856455406176469285521111357966039701355244308555590878078603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3426219613269115766348187737006538017742662856455406176469285521111357966039701355244308555590878078603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3426219613269115766348187737006538017742662856455406176469285521111357966039701355244308555590878078603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E2AtanP4 * (q11EdgeS004G032082E2AtanDown ^ 2)) = q11EdgeS004G032082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2AtanDown ^ 2) 4 q11EdgeS004G032082E2AtanP4 q11EdgeS004G032082E2AtanP5 q11EdgeS004G032082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_70fb9f494de55eef : q11EdgeS004G032082E2AtanP6 = N3.frac (17449309114098251197884911002486804743838791388183297714793070472172649358696387908931446863032998945248794144527102431445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanP6_exact : (q11EdgeS004G032082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G032082E2AtanP6 = N3.frac (17449309114098251197884911002486804743838791388183297714793070472172649358696387908931446863032998945248794144527102431445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_70fb9f494de55eef
  have hBridge2 : q11EdgeS004G032082E2AtanP5 = N3.frac (3426219613269115766348187737006538017742662856455406176469285521111357966039701355244308555590878078603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f116acc6ea0718ef
  have hBridge3 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71364383715 : Int) * (-71364383715 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5092875263021757201225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082E2AtanDown ^ 2) = (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanDown) := pow_two q11EdgeS004G032082E2AtanDown
  have hBridge10 : (q11EdgeS004G032082E2AtanDown ^ 2) = N3.frac (5092875263021757201225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3426219613269115766348187737006538017742662856455406176469285521111357966039701355244308555590878078603515625 : Int) * (5092875263021757201225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17449309114098251197884911002486804743838791388183297714793070472172649358696387908931446863032998945248794144527102431445556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082E2AtanP5 * (q11EdgeS004G032082E2AtanDown ^ 2)) = N3.frac (17449309114098251197884911002486804743838791388183297714793070472172649358696387908931446863032998945248794144527102431445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17449309114098251197884911002486804743838791388183297714793070472172649358696387908931446863032998945248794144527102431445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17449309114098251197884911002486804743838791388183297714793070472172649358696387908931446863032998945248794144527102431445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082E2AtanP5 * (q11EdgeS004G032082E2AtanDown ^ 2)) = q11EdgeS004G032082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082E2AtanDown ^ 2) 5 q11EdgeS004G032082E2AtanP5 q11EdgeS004G032082E2AtanP6 q11EdgeS004G032082E2AtanP5_exact hBridge19
def q11EdgeS004G032082E2AtanSeries : QI := ⟨((-222692079899166123022344110015873204192080867355789000810469123890128578739757181917571329025527971442937283803787328497397585520568776224123869158668469520215 : Rat) / (1001 * 2 ^ 520)), ((-222692079896041060953562360048495762132211388609312097676217715632960832246573982935575245067501911743352295543178584606860950945145442042780221652432830085289 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G032082E2AtanShifted : QI := ⟨((295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461 : Rat) / (477313995361328125 * 2 ^ 520)), ((295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G032082E2AtanPositive : QI := ⟨((295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461 : Rat) / (477313995361328125 * 2 ^ 520)), ((295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G032082E2AtanValue : QI := ⟨((-99046232657 : Rat) / 549755813888), ((-6190389541 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_4e08ffbef1ad084b : q11EdgeS004G032082E2AtanSeries.lo = N3.frac (-222692079899166123022344110015873204192080867355789000810469123890128578739757181917571329025527971442937283803787328497397585520568776224123869158668469520215) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_988aaf997787e478 : q11EdgeS004G032082E2AtanSeries.hi = N3.frac (-222692079896041060953562360048495762132211388609312097676217715632960832246573982935575245067501911743352295543178584606860950945145442042780221652432830085289) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanSeries_exact : atser q11EdgeS004G032082E2AtanRatio = q11EdgeS004G032082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082E2AtanRatio q11EdgeS004G032082E2AtanDown q11EdgeS004G032082E2AtanUp q11EdgeS004G032082E2AtanH0 q11EdgeS004G032082E2AtanP6 q11EdgeS004G032082E2AtanSeries
    q11EdgeS004G032082E2AtanDown_exact q11EdgeS004G032082E2AtanUp_exact q11EdgeS004G032082E2AtanH0_exact q11EdgeS004G032082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E2AtanDown = N3.frac (-71364383715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082E2AtanUp = N3.frac (-35682191857) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G032082E2AtanH0 = N3.frac (198554734138859503147310199333155946366951052045153191703679954538085361887183210051574163267224768662771042097318361014177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64b917b22f263bf2
  have hBridge7 : q11EdgeS004G032082E2AtanP6 = N3.frac (17449309114098251197884911002486804743838791388183297714793070472172649358696387908931446863032998945248794144527102431445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_70fb9f494de55eef
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-71364383715 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71364383714 rfl
  have hBridge11 : q11EdgeS004G032082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-71364383715 : Int) * (198554734138859503147310199333155946366951052045153191703679954538085361887183210051574163267224768662771042097318361014177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-14169736235515379675078895235344478078465055072773247878698370853209679347141579142625983527182286474002100083423445887930623982927555 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanH0) = N3.frac (-14169736235515379675078895235344478078465055072773247878698370853209679347141579142625983527182286474002100083423445887930623982927555) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G032082E2AtanDown) = N3.frac (71364383715) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-71364383715) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (71364383715 : Int) * (17449309114098251197884911002486804743838791388183297714793070472172649358696387908931446863032998945248794144527102431445556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1245259191180154314696317185190093652963593790728150374872575312999165178562157698917470249563619985435925221471077305134790186233328857421875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G032082E2AtanDown) * q11EdgeS004G032082E2AtanP6) = N3.frac (1245259191180154314696317185190093652963593790728150374872575312999165178562157698917470249563619985435925221471077305134790186233328857421875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1245259191180154314696317185190093652963593790728150374872575312999165178562157698917470249563619985435925221471077305134790186233328857421875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1245259191180154314696317185190093652963593790728150374872575312999165178562157698917470249563619985435925221471077305134790186233328857421875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G032082E2AtanDown) * q11EdgeS004G032082E2AtanP6) / (13 : Rat)) = N3.frac (1245259191180154314696317185190093652963593790728150374872575312999165178562157698917470249563619985435925221471077305134790186233328857421875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-14169736235515379675078895235344478078465055072773247878698370853209679347141579142625983527182286474002100083423445887930623982927555 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1245259191180154314696317185190093652963593790728150374872575312999165178562157698917470249563619985435925221471077305134790186233328857421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-222692079899166123022344110015873204192080867355789000810469123890128578739757181917571329025527971442937283803787328497397585520568776224123869158668469520215 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanH0) - (((-q11EdgeS004G032082E2AtanDown) * q11EdgeS004G032082E2AtanP6) / (13 : Rat))) = N3.frac (-222692079899166123022344110015873204192080867355789000810469123890128578739757181917571329025527971442937283803787328497397585520568776224123869158668469520215) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-14169736235515379675078895235344478078465055072773247878698370853209679347141579142625983527182286474002100083423445887930623982927555 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1245259191180154314696317185190093652963593790728150374872575312999165178562157698917470249563619985435925221471077305134790186233328857421875 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-222692079899165931252428668272108740959234348081366444417025351754970848363158980046133830453242338152518851006309571364913478974663785466435189226024426551465 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanH0) + (((-q11EdgeS004G032082E2AtanDown) * q11EdgeS004G032082E2AtanP6) / (13 : Rat))) = N3.frac (-222692079899165931252428668272108740959234348081366444417025351754970848363158980046133830453242338152518851006309571364913478974663785466435189226024426551465) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-35682191857 : Int) * 1099511627776 - (-71364383715 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G032082E2AtanUp - q11EdgeS004G032082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-222692079899165931252428668272108740959234348081366444417025351754970848363158980046133830453242338152518851006309571364913478974663785466435189226024426551465 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-222692079896041060953562360048495762132211388609312097676217715632960832246573982935575245067501911743352295543178584606860950945145442042780221652432830085289 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanH0) + (((-q11EdgeS004G032082E2AtanDown) * q11EdgeS004G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G032082E2AtanUp - q11EdgeS004G032082E2AtanDown)) = N3.frac (-222692079896041060953562360048495762132211388609312097676217715632960832246573982935575245067501911743352295543178584606860950945145442042780221652432830085289) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G032082E2AtanSeries.lo = N3.frac (-222692079899166123022344110015873204192080867355789000810469123890128578739757181917571329025527971442937283803787328497397585520568776224123869158668469520215) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e08ffbef1ad084b
  have hBridge53 : q11EdgeS004G032082E2AtanSeries.hi = N3.frac (-222692079896041060953562360048495762132211388609312097676217715632960832246573982935575245067501911743352295543178584606860950945145442042780221652432830085289) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_988aaf997787e478
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-222692079899166123022344110015873204192080867355789000810469123890128578739757181917571329025527971442937283803787328497397585520568776224123869158668469520215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-222692079899166123022344110015873204192080867355789000810469123890128578739757181917571329025527971442937283803787328497397585520568776224123869158668469520215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanH0) - (((-q11EdgeS004G032082E2AtanDown) * q11EdgeS004G032082E2AtanP6) / (13 : Rat))) = q11EdgeS004G032082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-222692079896041060953562360048495762132211388609312097676217715632960832246573982935575245067501911743352295543178584606860950945145442042780221652432830085289 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-222692079896041060953562360048495762132211388609312097676217715632960832246573982935575245067501911743352295543178584606860950945145442042780221652432830085289 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G032082E2AtanDown * q11EdgeS004G032082E2AtanH0) + (((-q11EdgeS004G032082E2AtanDown) * q11EdgeS004G032082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G032082E2AtanUp - q11EdgeS004G032082E2AtanDown)) = q11EdgeS004G032082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3fd535c545cc17cb : q11EdgeS004G032082E2AtanShifted.lo = N3.frac (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ea18518b5751852 : q11EdgeS004G032082E2AtanShifted.hi = N3.frac (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanShifted_exact : atanS q11EdgeS004G032082E2AtanReduced = q11EdgeS004G032082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082E2AtanReduced q11EdgeS004G032082E2AtanRatio q11EdgeS004G032082E2AtanIndex q11EdgeS004G032082E2AtanSeries q11EdgeS004G032082E2AtanShifted
    q11EdgeS004G032082E2AtanIndex_exact q11EdgeS004G032082E2AtanRatio_exact q11EdgeS004G032082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082E2AtanSeries.lo = N3.frac (-222692079899166123022344110015873204192080867355789000810469123890128578739757181917571329025527971442937283803787328497397585520568776224123869158668469520215) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e08ffbef1ad084b
  have hBridge9 : q11EdgeS004G032082E2AtanSeries.hi = N3.frac (-222692079896041060953562360048495762132211388609312097676217715632960832246573982935575245067501911743352295543178584606860950945145442042780221652432830085289) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_988aaf997787e478
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-222692079899166123022344110015873204192080867355789000810469123890128578739757181917571329025527971442937283803787328497397585520568776224123869158668469520215 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G032082E2AtanSeries.lo) = N3.frac (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-222692079896041060953562360048495762132211388609312097676217715632960832246573982935575245067501911743352295543178584606860950945145442042780221652432830085289 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G032082E2AtanSeries.hi) = N3.frac (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082E2AtanShifted.lo = N3.frac (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fd535c545cc17cb
  have hBridge21 : q11EdgeS004G032082E2AtanShifted.hi = N3.frac (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ea18518b5751852
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G032082E2AtanSeries.lo) = q11EdgeS004G032082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G032082E2AtanSeries.hi) = q11EdgeS004G032082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1cdefc554095b572 : q11EdgeS004G032082E2AtanPositive.lo = N3.frac (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3571b95c5af6dd63 : q11EdgeS004G032082E2AtanPositive.hi = N3.frac (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G032082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082E2AtanPositive_exact : atanP q11EdgeS004G032082E2AtanMagnitude = q11EdgeS004G032082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082E2AtanMagnitude q11EdgeS004G032082E2AtanReduced q11EdgeS004G032082E2AtanShifted q11EdgeS004G032082E2AtanPositive
    q11EdgeS004G032082E2AtanReduced_exact q11EdgeS004G032082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E2AtanMagnitude = N3.frac (70701579225297305431) (388173723612500000000) := rfl
  have hInt5 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (70701579225297305431 : Int) * 1 ≤ (1 : Int) * 388173723612500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317472144387202694569 rfl
  have hBridge8 : q11EdgeS004G032082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082E2AtanShifted.lo = N3.frac (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fd535c545cc17cb
  have hBridge10 : q11EdgeS004G032082E2AtanShifted.hi = N3.frac (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7ea18518b5751852
  have hBridge11 : q11EdgeS004G032082E2AtanPositive.lo = N3.frac (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cdefc554095b572
  have hBridge12 : q11EdgeS004G032082E2AtanPositive.hi = N3.frac (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3571b95c5af6dd63
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G032082E2AtanShifted.lo = q11EdgeS004G032082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G032082E2AtanShifted.hi = q11EdgeS004G032082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G032082E2AtanValue_exact : atanI q11EdgeS004G032082E2AtanArgument = q11EdgeS004G032082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082E2AtanArgument q11EdgeS004G032082E2AtanMagnitude q11EdgeS004G032082E2AtanPositive q11EdgeS004G032082E2AtanValue
    q11EdgeS004G032082E2AtanMagnitude_exact q11EdgeS004G032082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E2AtanArgument = N3.frac (-70701579225297305431) (388173723612500000000) := rfl
  have hInt5 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-70701579225297305431 : Int) * 1 < (0 : Int) * 388173723612500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70701579225297305430 rfl
  have hBridge8 : q11EdgeS004G032082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082E2AtanPositive.lo = N3.frac (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cdefc554095b572
  have hBridge10 : q11EdgeS004G032082E2AtanPositive.hi = N3.frac (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3571b95c5af6dd63
  have hBridge11 : (-q11EdgeS004G032082E2AtanPositive.hi) = N3.frac (-295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-198092465314 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 338409167105083607619327210611287693609592172684149834831324748571012941302894964149290290715335832531744202394163248684881379842495037867860601802068080185821494824023359488 rfl
  have hInt14 : (-295168524402750735782183583252311122959348161340512869273136985273046538975420800134196475812471875997063695786145927959648481471778215998175975785631263201419111239205611587 : Int) * 1099511627776 < ((-198092465314 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1299922832146935398322274232650925682074837171360404092305062581161102023797644650569786390493779198122274583011680566855231857058720601355330326256414607814178505175976640511 rfl
  have hBridge15 : (rdn (-q11EdgeS004G032082E2AtanPositive.hi)) = N3.frac (-198092465314) 1099511627776 := root129_rdn_cert (-198092465314 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G032082E2AtanPositive.lo) = N3.frac (-295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-198092465312 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 338509713373240895244301773388602827912979691672851692365075732044016066622677750217507883833722908487758332275647166659640707024242841851180436993026099142658318039215243263 rfl
  have hInt19 : (-295168524401260590062820650844374939800203587439166005648212271664967012451836883992380902747378304616563059465597460371190940872371875151046723058016213936805775342561302461 : Int) * 1099511627776 ≤ (-198092465312 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1299822285878778110697299669873610547771449652371702234771311597688098898477861864501568797375392122166260453130196648880472529876972797372010491065456588857341681960784756736 rfl
  have hBridge20 : (rup (-q11EdgeS004G032082E2AtanPositive.lo)) = N3.frac (-198092465312) 1099511627776 := root129_rup_cert (-198092465312 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G032082E2AtanValue.lo = N3.frac (-99046232657) (549755813888) := rfl
  have hBridge22 : q11EdgeS004G032082E2AtanValue.hi = N3.frac (-6190389541) (34359738368) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-198092465314 : Int) * 549755813888 = (-99046232657 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G032082E2AtanPositive.hi)) = q11EdgeS004G032082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-198092465312 : Int) * 34359738368 = (-6190389541 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G032082E2AtanPositive.lo)) = q11EdgeS004G032082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G032082E2 : EV := ⟨⟨((1710136175 : Rat) / 274877906944), ((6840544703 : Rat) / 1099511627776)⟩, ⟨((-54417740725 : Rat) / 2199023255552), ((-27208870361 : Rat) / 1099511627776)⟩, ⟨((-99046232657 : Rat) / 549755813888), ((-6190389541 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G032082E2AtU_exact : edge q11EdgeS004G032082E2U q11EdgeS004G032082Y = q11EdgeS004G032082E2 := by
  refine q11Edge082_exact q11EdgeS004G032082E2U q11EdgeS004G032082Y q11EdgeS004G032082E2LogArgument q11EdgeS004G032082E2AtanArgument q11EdgeS004G032082E2LogValue q11EdgeS004G032082E2AtanValue q11EdgeS004G032082E2
    q11EdgeS004G032082E2LogArgument_exact q11EdgeS004G032082E2AtanArgument_exact q11EdgeS004G032082E2LogValue_exact q11EdgeS004G032082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082E2U = N3.frac (-70701579225297305431) (404445669809923405000) := rfl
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
  have hInt16 : 0 < (404445669809923405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404445669809923404999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-70701579225297305431 : Int) * 1 < (0 : Int) * 404445669809923405000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70701579225297305430 rfl
  have hBridge19 : q11EdgeS004G032082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082E2LogValue.lo = N3.frac (-54417740725) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G032082E2LogValue.hi = N3.frac (-27208870361) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-54417740725 : Int) * (2199023255552 : Int) = (-54417740725 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.lo) = N3.frac (-54417740725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-27208870361 : Int) * (1099511627776 : Int) = (-27208870361 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.hi) = N3.frac (-27208870361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082E2AtanValue.lo = N3.frac (-99046232657) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G032082E2AtanValue.hi = N3.frac (-6190389541) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-27208870361 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1126720498137 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1126720498137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-70701579225297305431 : Int) * (-1126720498137 : Int) * (444692716759663503549430497280000 : Int) = (79660918563799550527140155482047 : Int) * 404445669809923405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.hi) - (1 : Rat))) = N3.frac (79660918563799550527140155482047) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (-99046232657 : Int) * (1389664739873948448591970304 : Int) = (-240294655876610559458828125 : Int) * 80889133961984681 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082E2AtanValue.lo) = N3.frac (-240294655876610559458828125) (1389664739873948448591970304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1389664739873948448591970304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((79660918563799550527140155482047 : Int) * 1389664739873948448591970304 + (-240294655876610559458828125 : Int) * 444692716759663503549430497280000) * (444692716759663503549430497280000 : Int) = (2766628683284171500315155482047 : Int) * 444692716759663503549430497280000 * 1389664739873948448591970304 := rfl
  have hBridge57 : ((q11EdgeS004G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E2AtanValue.lo)) = N3.frac (2766628683284171500315155482047) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-54417740725 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2253440996277 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2253440996277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-70701579225297305431 : Int) * (-2253440996277 : Int) * (889385433519327007098860994560000 : Int) = (159321837127811205791956202880387 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.lo) - (1 : Rat))) = N3.frac (159321837127811205791956202880387) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86854046242121778036998144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (-6190389541 : Int) * (86854046242121778036998144 : Int) = (-15018415992136529605390625 : Int) * 80889133961984681 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082E2AtanValue.hi) = N3.frac (-15018415992136529605390625) (86854046242121778036998144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86854046242121778036998144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((159321837127811205791956202880387 : Int) * 86854046242121778036998144 + (-15018415992136529605390625 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (5533257368333142632756202880387 : Int) * 889385433519327007098860994560000 * 86854046242121778036998144 := rfl
  have hBridge77 : ((q11EdgeS004G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E2AtanValue.hi)) = N3.frac (5533257368333142632756202880387) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (444692716759663503549430497280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (6840544700 : Int) * 444692716759663503549430497280000 ≤ (2766628683284171500315155482047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250633614898576724880958498537472 rfl
  have hInt80 : (2766628683284171500315155482047 : Int) * 1099511627776 < ((6840544700 : Int)+1) * 444692716759663503549430497280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194059101861086778668471998742527 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E2AtanValue.lo))) = N3.frac (6840544700) 1099511627776 := root129_rdn_cert (6840544700 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((6840544703 : Int)-1) * 889385433519327007098860994560000 < (5533257368333142632756202880387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662914078975724839803351373709311 rfl
  have hInt84 : (5533257368333142632756202880387 : Int) * 1099511627776 ≤ (6840544703 : Int) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226471354543602167295509620850688 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E2AtanValue.hi))) = N3.frac (6840544703) 1099511627776 := root129_rup_cert (6840544703 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082E2.g.lo = N3.frac (1710136175) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6840544700 : Int) * 274877906944 = (1710136175 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E2AtanValue.lo))) = q11EdgeS004G032082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082E2.g.hi = N3.frac (6840544703) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6840544703 : Int) * 1099511627776 = (6840544703 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082E2AtanValue.hi))) = q11EdgeS004G032082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082E2.l.lo = N3.frac (-54417740725) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-54417740725 : Int) * 2199023255552 = (-54417740725 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.lo) = q11EdgeS004G032082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082E2.l.hi = N3.frac (-27208870361) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-27208870361 : Int) * 1099511627776 = (-27208870361 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082E2LogValue.hi) = q11EdgeS004G032082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082E2.a.lo = N3.frac (-99046232657) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-99046232657 : Int) * 549755813888 = (-99046232657 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G032082E2AtanValue.lo = q11EdgeS004G032082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082E2.a.hi = N3.frac (-6190389541) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-6190389541 : Int) * 34359738368 = (-6190389541 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G032082E2AtanValue.hi = q11EdgeS004G032082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082E2_exact : edge (q11EdgeS004G032082X - 2) q11EdgeS004G032082Y = q11EdgeS004G032082E2 := by
  rw [q11EdgeS004G032082E2U_exact]
  exact q11EdgeS004G032082E2AtU_exact

end Li2Lean.P0.Q11Data
end
