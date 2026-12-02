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
def q11EdgeS004G032082P02U : Rat := ((535966925489587802069 : Rat) / 404445669809923405000)
def q11EdgeS004G032082P02LogArgument : Rat := ((437939384921954902874713601584754320680761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082P02AtanArgument : Rat := ((535966925489587802069 : Rat) / 388173723612500000000)
theorem q11EdgeS004G032082P02U_exact : q11EdgeS004G032082X - pinnedEdge 2 = q11EdgeS004G032082P02U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 32 - (16 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (535966925489587802069 : Int) * 404445669809923405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G032082X - pinnedEdge 2) = N3.frac (535966925489587802069) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082P02U = N3.frac (535966925489587802069) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (535966925489587802069 : Int) * 404445669809923405000 = (535966925489587802069 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X - pinnedEdge 2) = q11EdgeS004G032082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082P02LogArgument_exact : q11EdgeS004G032082P02U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082P02LogArgument := by
  have hBridge1 : q11EdgeS004G032082P02U = N3.frac (535966925489587802069) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (535966925489587802069 : Int) * (535966925489587802069 : Int) * (163576299827997588403941811966794025000000 : Int) = (287260545218761362824557351584754320680761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082P02U * q11EdgeS004G032082P02U) = N3.frac (287260545218761362824557351584754320680761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02U ^ 2) = (q11EdgeS004G032082P02U * q11EdgeS004G032082P02U) := pow_two q11EdgeS004G032082P02U
  have hBridge8 : (q11EdgeS004G032082P02U ^ 2) = N3.frac (287260545218761362824557351584754320680761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((287260545218761362824557351584754320680761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (437939384921954902874713601584754320680761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082P02U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (437939384921954902874713601584754320680761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082P02LogArgument = N3.frac (437939384921954902874713601584754320680761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (437939384921954902874713601584754320680761 : Int) * 163576299827997588403941811966794025000000 = (437939384921954902874713601584754320680761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082P02U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082P02AtanArgument_exact : q11EdgeS004G032082P02U / q11EdgeS004G032082Y = q11EdgeS004G032082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G032082P02U = N3.frac (535966925489587802069) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (535966925489587802069 : Int) * 80889133961984681 * (388173723612500000000 : Int) = (535966925489587802069 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082P02U / q11EdgeS004G032082Y) = N3.frac (535966925489587802069) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082P02AtanArgument = N3.frac (535966925489587802069) (388173723612500000000) := rfl
  have hInt10 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (535966925489587802069 : Int) * 388173723612500000000 = (535966925489587802069 : Int) * 388173723612500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082P02U / q11EdgeS004G032082Y) = q11EdgeS004G032082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082P02LogK : Int := 2
def q11EdgeS004G032082P02LogDown : Rat := ((735924835213 : Rat) / 1099511627776)
def q11EdgeS004G032082P02LogUp : Rat := ((367962417607 : Rat) / 549755813888)
def q11EdgeS004G032082P02LogY : Rat := ((-363586792563 : Rat) / 1835436462989)
theorem q11EdgeS004G032082P02LogK_exact : logRed q11EdgeS004G032082P02LogArgument = q11EdgeS004G032082P02LogK := by
  have hBridge1 : q11EdgeS004G032082P02LogArgument = N3.frac (437939384921954902874713601584754320680761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15916165860001406613862975697335134319159 : Int) * 437939384921954902874713601584754320680761 + (42612015887229402405954340920804179042445 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082P02LogArgument.num = (437939384921954902874713601584754320680761 : Int) ∧ q11EdgeS004G032082P02LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (-15916165860001406613862975697335134319159) (42612015887229402405954340920804179042445) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 437939384921954902874713601584754320680761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (437939384921954902874713601584754320680761 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 437939384921954902874713601584754320680761 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (437939384921954902874713601584754320680761 : Int) * 1 * (654305199311990353615767247867176100000000 : Int) = (437939384921954902874713601584754320680761 : Int) * 163576299827997588403941811966794025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082P02LogArgument / pow2z (2 : Int)) = N3.frac (437939384921954902874713601584754320680761) (654305199311990353615767247867176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (437939384921954902874713601584754320680761 : Int) * 3 ≤ (4 : Int) * 654305199311990353615767247867176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1303402642482096705838928186714441437957717 rfl
  have hBridge42 : (q11EdgeS004G032082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (654305199311990353615767247867176100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654305199311990353615767247867176099999999 rfl
  have hInt45 : (2 : Int) * 654305199311990353615767247867176100000000 ≤ (437939384921954902874713601584754320680761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5207756141884001392606309019910762042283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G032082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 437939384921954902874713601584754320680761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G032082P02LogDown_exact : rdn (q11EdgeS004G032082P02LogArgument / pow2z q11EdgeS004G032082P02LogK) = q11EdgeS004G032082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G032082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P02LogArgument = N3.frac (437939384921954902874713601584754320680761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (654305199311990353615767247867176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437939384921954902874713601584754320680761 : Int) * 1 * (654305199311990353615767247867176100000000 : Int) = (437939384921954902874713601584754320680761 : Int) * 163576299827997588403941811966794025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P02LogArgument / pow2z q11EdgeS004G032082P02LogK) = N3.frac (437939384921954902874713601584754320680761) (654305199311990353615767247867176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (654305199311990353615767247867176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735924835213 : Int) * 654305199311990353615767247867176100000000 ≤ (437939384921954902874713601584754320680761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73244020111223263046659252600618256417536 rfl
  have hInt18 : (437939384921954902874713601584754320680761 : Int) * 1099511627776 < ((735924835213 : Int)+1) * 654305199311990353615767247867176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581061179200767090569107995266557843582463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082P02LogArgument / pow2z q11EdgeS004G032082P02LogK)) = N3.frac (735924835213) 1099511627776 := root129_rdn_cert (735924835213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P02LogDown = N3.frac (735924835213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735924835213 : Int) * 1099511627776 = (735924835213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082P02LogArgument / pow2z q11EdgeS004G032082P02LogK)) = q11EdgeS004G032082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P02LogUp_exact : rup (q11EdgeS004G032082P02LogArgument / pow2z q11EdgeS004G032082P02LogK) = q11EdgeS004G032082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G032082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P02LogArgument = N3.frac (437939384921954902874713601584754320680761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (654305199311990353615767247867176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437939384921954902874713601584754320680761 : Int) * 1 * (654305199311990353615767247867176100000000 : Int) = (437939384921954902874713601584754320680761 : Int) * 163576299827997588403941811966794025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P02LogArgument / pow2z q11EdgeS004G032082P02LogK) = N3.frac (437939384921954902874713601584754320680761) (654305199311990353615767247867176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (654305199311990353615767247867176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735924835214 : Int)-1) * 654305199311990353615767247867176100000000 < (437939384921954902874713601584754320680761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73244020111223263046659252600618256417535 rfl
  have hInt18 : (437939384921954902874713601584754320680761 : Int) * 1099511627776 ≤ (735924835214 : Int) * 654305199311990353615767247867176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581061179200767090569107995266557843582464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082P02LogArgument / pow2z q11EdgeS004G032082P02LogK)) = N3.frac (735924835214) 1099511627776 := root129_rup_cert (735924835214 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P02LogUp = N3.frac (367962417607) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735924835214 : Int) * 549755813888 = (367962417607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082P02LogArgument / pow2z q11EdgeS004G032082P02LogK)) = q11EdgeS004G032082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P02LogY_exact : logCoordinate q11EdgeS004G032082P02LogDown = q11EdgeS004G032082P02LogY := by
  have hBridge1 : q11EdgeS004G032082P02LogDown = N3.frac (735924835213) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((735924835213 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-363586792563 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082P02LogDown - (1 : Rat)) = N3.frac (-363586792563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((735924835213 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1835436462989 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082P02LogDown + (1 : Rat)) = N3.frac (1835436462989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-363586792563 : Int) * 1099511627776 * (1835436462989 : Int) = (-363586792563 : Int) * 1099511627776 * (1835436462989 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082P02LogDown - (1 : Rat)) / (q11EdgeS004G032082P02LogDown + (1 : Rat))) = N3.frac (-363586792563) (1835436462989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082P02LogDown = ((q11EdgeS004G032082P02LogDown - (1 : Rat)) / (q11EdgeS004G032082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082P02LogDown = N3.frac (-363586792563) (1835436462989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt23 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-363586792563 : Int) * 1835436462989 = (-363586792563 : Int) * 1835436462989 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082P02LogDown = q11EdgeS004G032082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082P02LogH0 : Rat := ((169291031153780814636926784066573192066720139500317312275486342343913658341345268283176912087201917392882455633858867278836332 : Rat) / 167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385)
def q11EdgeS004G032082P02LogH1 : Rat := ((50789158712768338775726509097656360830963031246468804640977200339348466655335236301837570640926711489 : Rat) / 148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555)
def q11EdgeS004G032082P02LogH2 : Rat := ((3029040708006501575055840982743903073167523280712087691645477495707426335072 : Rat) / 14719628888251967451757701935475670408072200834374025973434572779231621020985)
def q11EdgeS004G032082P02LogH3 : Rat := ((128771438131856909902306692442170351052043295201575 : Rat) / 873872647423100113158279788845137555987384705203357)
def q11EdgeS004G032082P02LogH4 : Rat := ((38246855307901528363936052 : Rat) / 333513873957287505914597979)
def q11EdgeS004G032082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P02LogP1 : Rat := ((132195355726249992108969 : Rat) / 3368827009669570766814121)
def q11EdgeS004G032082P02LogP2 : Rat := ((17475612075589776578623762316267534768370242961 : Rat) / 11348995421079222248808828426560227999836165002641)
def q11EdgeS004G032082P02LogP3 : Rat := ((2310194754866540481178332278606846150874798390895613954638843317217209 : Rat) / 38232802307147967407162862170066676384603119050322145385544344881121093561)
def q11EdgeS004G032082P02LogP4 : Rat := ((305397017416499219023247051644882949950363012123436997280664202357959034905486615946170047521 : Rat) / 128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881)
def q11EdgeS004G032082P02LogP5 : Rat := ((40372067355109878604836123319396557970999507979605845800534568222167436568619022345934423984034505450804073740315849 : Rat) / 433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601)
def q11EdgeS004G032082P02LogP6 : Rat := ((5336999805412875064244530342533580450467510855446579973411453496722276324739579913995169810518498677262275522033902442621859525131685749681 : Rat) / 1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721)
theorem q11EdgeS004G032082P02LogH6_exact : hsum (q11EdgeS004G032082P02LogY ^ 2) 6 0 = q11EdgeS004G032082P02LogH6 := by
  have hBridge1 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt2 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge6 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge8 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082P02LogH5_exact : hsum (q11EdgeS004G032082P02LogY ^ 2) 5 1 = q11EdgeS004G032082P02LogH5 := by
  have hBridge1 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt2 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge6 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge8 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132195355726249992108969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3368827009669570766814121 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH6)) = q11EdgeS004G032082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 5 0 q11EdgeS004G032082P02LogH6 q11EdgeS004G032082P02LogH5 q11EdgeS004G032082P02LogH6_exact hBridge32
theorem q11EdgeS004G032082P02LogH4_exact : hsum (q11EdgeS004G032082P02LogY ^ 2) 4 2 = q11EdgeS004G032082P02LogH4 := by
  have hBridge1 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt2 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge6 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge8 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P02LogH4 = N3.frac (38246855307901528363936052) (333513873957287505914597979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37057097106365278434955331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132195355726249992108969 : Int) * (1 : Int) * (37057097106365278434955331 : Int) = (132195355726249992108969 : Int) * 3368827009669570766814121 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH5) = N3.frac (132195355726249992108969) (37057097106365278434955331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37057097106365278434955331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (333513873957287505914597979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37057097106365278434955331 + (132195355726249992108969 : Int) * 9) * (333513873957287505914597979 : Int) = (38246855307901528363936052 : Int) * 9 * 37057097106365278434955331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH5)) = N3.frac (38246855307901528363936052) (333513873957287505914597979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (333513873957287505914597979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333513873957287505914597979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38246855307901528363936052 : Int) * 333513873957287505914597979 = (38246855307901528363936052 : Int) * 333513873957287505914597979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH5)) = q11EdgeS004G032082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 4 1 q11EdgeS004G032082P02LogH5 q11EdgeS004G032082P02LogH4 q11EdgeS004G032082P02LogH5_exact hBridge32
theorem q11EdgeS004G032082P02LogH3_exact : hsum (q11EdgeS004G032082P02LogY ^ 2) 3 3 = q11EdgeS004G032082P02LogH3 := by
  have hBridge1 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt2 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge6 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge8 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P02LogH3 = N3.frac (128771438131856909902306692442170351052043295201575) (873872647423100113158279788845137555987384705203357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P02LogH4 = N3.frac (38246855307901528363936052) (333513873957287505914597979) := rfl
  have hInt19 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (333513873957287505914597979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124838949631871444736897112692162507998197815029051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132195355726249992108969 : Int) * (38246855307901528363936052 : Int) * (124838949631871444736897112692162507998197815029051 : Int) = (561784071426495023629939964286834721977925738932 : Int) * 3368827009669570766814121 * 333513873957287505914597979 := rfl
  have hBridge23 : ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH4) = N3.frac (561784071426495023629939964286834721977925738932) (124838949631871444736897112692162507998197815029051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124838949631871444736897112692162507998197815029051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (873872647423100113158279788845137555987384705203357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124838949631871444736897112692162507998197815029051 + (561784071426495023629939964286834721977925738932 : Int) * 7) * (873872647423100113158279788845137555987384705203357 : Int) = (128771438131856909902306692442170351052043295201575 : Int) * 7 * 124838949631871444736897112692162507998197815029051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH4)) = N3.frac (128771438131856909902306692442170351052043295201575) (873872647423100113158279788845137555987384705203357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (873872647423100113158279788845137555987384705203357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (873872647423100113158279788845137555987384705203357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128771438131856909902306692442170351052043295201575 : Int) * 873872647423100113158279788845137555987384705203357 = (128771438131856909902306692442170351052043295201575 : Int) * 873872647423100113158279788845137555987384705203357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH4)) = q11EdgeS004G032082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 3 2 q11EdgeS004G032082P02LogH4 q11EdgeS004G032082P02LogH3 q11EdgeS004G032082P02LogH4_exact hBridge32
theorem q11EdgeS004G032082P02LogH2_exact : hsum (q11EdgeS004G032082P02LogY ^ 2) 2 4 = q11EdgeS004G032082P02LogH2 := by
  have hBridge1 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt2 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge6 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge8 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P02LogH2 = N3.frac (3029040708006501575055840982743903073167523280712087691645477495707426335072) (14719628888251967451757701935475670408072200834374025973434572779231621020985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P02LogH3 = N3.frac (128771438131856909902306692442170351052043295201575) (873872647423100113158279788845137555987384705203357) := rfl
  have hInt19 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (873872647423100113158279788845137555987384705203357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2943925777650393490351540387095134081614440166874805194686914555846324204197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132195355726249992108969 : Int) * (128771438131856909902306692442170351052043295201575 : Int) * (2943925777650393490351540387095134081614440166874805194686914555846324204197 : Int) = (17022986071221616940860119129753798310616622767456499391712587972220426175 : Int) * 3368827009669570766814121 * 873872647423100113158279788845137555987384705203357 := rfl
  have hBridge23 : ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH3) = N3.frac (17022986071221616940860119129753798310616622767456499391712587972220426175) (2943925777650393490351540387095134081614440166874805194686914555846324204197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2943925777650393490351540387095134081614440166874805194686914555846324204197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14719628888251967451757701935475670408072200834374025973434572779231621020985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2943925777650393490351540387095134081614440166874805194686914555846324204197 + (17022986071221616940860119129753798310616622767456499391712587972220426175 : Int) * 5) * (14719628888251967451757701935475670408072200834374025973434572779231621020985 : Int) = (3029040708006501575055840982743903073167523280712087691645477495707426335072 : Int) * 5 * 2943925777650393490351540387095134081614440166874805194686914555846324204197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH3)) = N3.frac (3029040708006501575055840982743903073167523280712087691645477495707426335072) (14719628888251967451757701935475670408072200834374025973434572779231621020985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14719628888251967451757701935475670408072200834374025973434572779231621020985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14719628888251967451757701935475670408072200834374025973434572779231621020985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3029040708006501575055840982743903073167523280712087691645477495707426335072 : Int) * 14719628888251967451757701935475670408072200834374025973434572779231621020985 = (3029040708006501575055840982743903073167523280712087691645477495707426335072 : Int) * 14719628888251967451757701935475670408072200834374025973434572779231621020985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH3)) = q11EdgeS004G032082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 2 3 q11EdgeS004G032082P02LogH3 q11EdgeS004G032082P02LogH2 q11EdgeS004G032082P02LogH3_exact hBridge32
theorem q11EdgeS004G032082P02LogH1_exact : hsum (q11EdgeS004G032082P02LogY ^ 2) 1 5 = q11EdgeS004G032082P02LogH1 := by
  have hBridge1 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt2 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge6 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge8 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P02LogH1 = N3.frac (50789158712768338775726509097656360830963031246468804640977200339348466655335236301837570640926711489) (148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P02LogH2 = N3.frac (3029040708006501575055840982743903073167523280712087691645477495707426335072) (14719628888251967451757701935475670408072200834374025973434572779231621020985) := rfl
  have hInt19 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14719628888251967451757701935475670408072200834374025973434572779231621020985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49587883371055703950796408041815066258224241059819378671641709190069578108537816987908455061735329185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132195355726249992108969 : Int) * (3029040708006501575055840982743903073167523280712087691645477495707426335072 : Int) * (49587883371055703950796408041815066258224241059819378671641709190069578108537816987908455061735329185 : Int) = (400425113904211608310033685280431524246263395549808656445163716426296182265806437976371859730460768 : Int) * 3368827009669570766814121 * 14719628888251967451757701935475670408072200834374025973434572779231621020985 := rfl
  have hBridge23 : ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH2) = N3.frac (400425113904211608310033685280431524246263395549808656445163716426296182265806437976371859730460768) (49587883371055703950796408041815066258224241059819378671641709190069578108537816987908455061735329185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49587883371055703950796408041815066258224241059819378671641709190069578108537816987908455061735329185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49587883371055703950796408041815066258224241059819378671641709190069578108537816987908455061735329185 + (400425113904211608310033685280431524246263395549808656445163716426296182265806437976371859730460768 : Int) * 3) * (148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555 : Int) = (50789158712768338775726509097656360830963031246468804640977200339348466655335236301837570640926711489 : Int) * 3 * 49587883371055703950796408041815066258224241059819378671641709190069578108537816987908455061735329185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH2)) = N3.frac (50789158712768338775726509097656360830963031246468804640977200339348466655335236301837570640926711489) (148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50789158712768338775726509097656360830963031246468804640977200339348466655335236301837570640926711489 : Int) * 148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555 = (50789158712768338775726509097656360830963031246468804640977200339348466655335236301837570640926711489 : Int) * 148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH2)) = q11EdgeS004G032082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 1 4 q11EdgeS004G032082P02LogH2 q11EdgeS004G032082P02LogH1 q11EdgeS004G032082P02LogH2_exact hBridge32
theorem q11EdgeS004G032082P02LogH0_exact : hsum (q11EdgeS004G032082P02LogY ^ 2) 0 6 = q11EdgeS004G032082P02LogH0 := by
  have hBridge1 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt2 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge6 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge8 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P02LogH0 = N3.frac (169291031153780814636926784066573192066720139500317312275486342343913658341345268283176912087201917392882455633858867278836332) (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P02LogH1 = N3.frac (50789158712768338775726509097656360830963031246468804640977200339348466655335236301837570640926711489) (148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555) := rfl
  have hInt19 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132195355726249992108969 : Int) * (50789158712768338775726509097656360830963031246468804640977200339348466655335236301837570640926711489 : Int) * (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 : Int) = (2238030301023793230528870474190577474156751383200522301457519498807334936588189981452749995902584927372776973881233637414947 : Int) * 3368827009669570766814121 * 148763650113167111852389224125445198774672723179458136014925127570208734325613450963725365185205987555 := rfl
  have hBridge23 : ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH1) = N3.frac (2238030301023793230528870474190577474156751383200522301457519498807334936588189981452749995902584927372776973881233637414947) (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 + (2238030301023793230528870474190577474156751383200522301457519498807334936588189981452749995902584927372776973881233637414947 : Int) * 1) * (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 : Int) = (169291031153780814636926784066573192066720139500317312275486342343913658341345268283176912087201917392882455633858867278836332 : Int) * 1 * 167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH1)) = N3.frac (169291031153780814636926784066573192066720139500317312275486342343913658341345268283176912087201917392882455633858867278836332) (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169291031153780814636926784066573192066720139500317312275486342343913658341345268283176912087201917392882455633858867278836332 : Int) * 167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 = (169291031153780814636926784066573192066720139500317312275486342343913658341345268283176912087201917392882455633858867278836332 : Int) * 167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P02LogY ^ 2) * q11EdgeS004G032082P02LogH1)) = q11EdgeS004G032082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 0 5 q11EdgeS004G032082P02LogH1 q11EdgeS004G032082P02LogH0 q11EdgeS004G032082P02LogH1_exact hBridge32
theorem q11EdgeS004G032082P02LogP0_exact : (q11EdgeS004G032082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P02LogP0 := by
  have hBridge1 : q11EdgeS004G032082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082P02LogP1_exact : (q11EdgeS004G032082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P02LogP1 := by
  have hBridge1 : q11EdgeS004G032082P02LogP1 = N3.frac (132195355726249992108969) (3368827009669570766814121) := rfl
  have hBridge2 : q11EdgeS004G032082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt4 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge8 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge10 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132195355726249992108969 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1 * 3368827009669570766814121 := rfl
  have hBridge15 : (q11EdgeS004G032082P02LogP0 * (q11EdgeS004G032082P02LogY ^ 2)) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132195355726249992108969 : Int) * 3368827009669570766814121 = (132195355726249992108969 : Int) * 3368827009669570766814121 := rfl
  have hBridge19 : (q11EdgeS004G032082P02LogP0 * (q11EdgeS004G032082P02LogY ^ 2)) = q11EdgeS004G032082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 0 q11EdgeS004G032082P02LogP0 q11EdgeS004G032082P02LogP1 q11EdgeS004G032082P02LogP0_exact hBridge19
theorem q11EdgeS004G032082P02LogP2_exact : (q11EdgeS004G032082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P02LogP2 := by
  have hBridge1 : q11EdgeS004G032082P02LogP2 = N3.frac (17475612075589776578623762316267534768370242961) (11348995421079222248808828426560227999836165002641) := rfl
  have hBridge2 : q11EdgeS004G032082P02LogP1 = N3.frac (132195355726249992108969) (3368827009669570766814121) := rfl
  have hBridge3 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt4 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge8 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge10 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge9.trans hBridge8
  have hInt11 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11348995421079222248808828426560227999836165002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132195355726249992108969 : Int) * (132195355726249992108969 : Int) * (11348995421079222248808828426560227999836165002641 : Int) = (17475612075589776578623762316267534768370242961 : Int) * 3368827009669570766814121 * 3368827009669570766814121 := rfl
  have hBridge15 : (q11EdgeS004G032082P02LogP1 * (q11EdgeS004G032082P02LogY ^ 2)) = N3.frac (17475612075589776578623762316267534768370242961) (11348995421079222248808828426560227999836165002641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11348995421079222248808828426560227999836165002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11348995421079222248808828426560227999836165002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17475612075589776578623762316267534768370242961 : Int) * 11348995421079222248808828426560227999836165002641 = (17475612075589776578623762316267534768370242961 : Int) * 11348995421079222248808828426560227999836165002641 := rfl
  have hBridge19 : (q11EdgeS004G032082P02LogP1 * (q11EdgeS004G032082P02LogY ^ 2)) = q11EdgeS004G032082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 1 q11EdgeS004G032082P02LogP1 q11EdgeS004G032082P02LogP2 q11EdgeS004G032082P02LogP1_exact hBridge19
theorem q11EdgeS004G032082P02LogP3_exact : (q11EdgeS004G032082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P02LogP3 := by
  have hBridge1 : q11EdgeS004G032082P02LogP3 = N3.frac (2310194754866540481178332278606846150874798390895613954638843317217209) (38232802307147967407162862170066676384603119050322145385544344881121093561) := rfl
  have hBridge2 : q11EdgeS004G032082P02LogP2 = N3.frac (17475612075589776578623762316267534768370242961) (11348995421079222248808828426560227999836165002641) := rfl
  have hBridge3 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt4 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge8 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge10 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge9.trans hBridge8
  have hInt11 : (11348995421079222248808828426560227999836165002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38232802307147967407162862170066676384603119050322145385544344881121093561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17475612075589776578623762316267534768370242961 : Int) * (132195355726249992108969 : Int) * (38232802307147967407162862170066676384603119050322145385544344881121093561 : Int) = (2310194754866540481178332278606846150874798390895613954638843317217209 : Int) * 11348995421079222248808828426560227999836165002641 * 3368827009669570766814121 := rfl
  have hBridge15 : (q11EdgeS004G032082P02LogP2 * (q11EdgeS004G032082P02LogY ^ 2)) = N3.frac (2310194754866540481178332278606846150874798390895613954638843317217209) (38232802307147967407162862170066676384603119050322145385544344881121093561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38232802307147967407162862170066676384603119050322145385544344881121093561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38232802307147967407162862170066676384603119050322145385544344881121093561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2310194754866540481178332278606846150874798390895613954638843317217209 : Int) * 38232802307147967407162862170066676384603119050322145385544344881121093561 = (2310194754866540481178332278606846150874798390895613954638843317217209 : Int) * 38232802307147967407162862170066676384603119050322145385544344881121093561 := rfl
  have hBridge19 : (q11EdgeS004G032082P02LogP2 * (q11EdgeS004G032082P02LogY ^ 2)) = q11EdgeS004G032082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 2 q11EdgeS004G032082P02LogP2 q11EdgeS004G032082P02LogP3 q11EdgeS004G032082P02LogP2_exact hBridge19
theorem q11EdgeS004G032082P02LogP4_exact : (q11EdgeS004G032082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P02LogP4 := by
  have hBridge1 : q11EdgeS004G032082P02LogP4 = N3.frac (305397017416499219023247051644882949950363012123436997280664202357959034905486615946170047521) (128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881) := rfl
  have hBridge2 : q11EdgeS004G032082P02LogP3 = N3.frac (2310194754866540481178332278606846150874798390895613954638843317217209) (38232802307147967407162862170066676384603119050322145385544344881121093561) := rfl
  have hBridge3 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt4 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge8 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge10 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge9.trans hBridge8
  have hInt11 : (38232802307147967407162862170066676384603119050322145385544344881121093561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2310194754866540481178332278606846150874798390895613954638843317217209 : Int) * (132195355726249992108969 : Int) * (128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881 : Int) = (305397017416499219023247051644882949950363012123436997280664202357959034905486615946170047521 : Int) * 38232802307147967407162862170066676384603119050322145385544344881121093561 * 3368827009669570766814121 := rfl
  have hBridge15 : (q11EdgeS004G032082P02LogP3 * (q11EdgeS004G032082P02LogY ^ 2)) = N3.frac (305397017416499219023247051644882949950363012123436997280664202357959034905486615946170047521) (128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305397017416499219023247051644882949950363012123436997280664202357959034905486615946170047521 : Int) * 128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881 = (305397017416499219023247051644882949950363012123436997280664202357959034905486615946170047521 : Int) * 128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881 := rfl
  have hBridge19 : (q11EdgeS004G032082P02LogP3 * (q11EdgeS004G032082P02LogY ^ 2)) = q11EdgeS004G032082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 3 q11EdgeS004G032082P02LogP3 q11EdgeS004G032082P02LogP4 q11EdgeS004G032082P02LogP3_exact hBridge19
theorem q11EdgeS004G032082P02LogP5_exact : (q11EdgeS004G032082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P02LogP5 := by
  have hBridge1 : q11EdgeS004G032082P02LogP5 = N3.frac (40372067355109878604836123319396557970999507979605845800534568222167436568619022345934423984034505450804073740315849) (433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601) := rfl
  have hBridge2 : q11EdgeS004G032082P02LogP4 = N3.frac (305397017416499219023247051644882949950363012123436997280664202357959034905486615946170047521) (128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881) := rfl
  have hBridge3 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt4 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge8 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge10 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge9.trans hBridge8
  have hInt11 : (128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305397017416499219023247051644882949950363012123436997280664202357959034905486615946170047521 : Int) * (132195355726249992108969 : Int) * (433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601 : Int) = (40372067355109878604836123319396557970999507979605845800534568222167436568619022345934423984034505450804073740315849 : Int) * 128799697067677153118951709199519652618764262493037347199069374519661241840357966202359623536974881 * 3368827009669570766814121 := rfl
  have hBridge15 : (q11EdgeS004G032082P02LogP4 * (q11EdgeS004G032082P02LogY ^ 2)) = N3.frac (40372067355109878604836123319396557970999507979605845800534568222167436568619022345934423984034505450804073740315849) (433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40372067355109878604836123319396557970999507979605845800534568222167436568619022345934423984034505450804073740315849 : Int) * 433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601 = (40372067355109878604836123319396557970999507979605845800534568222167436568619022345934423984034505450804073740315849 : Int) * 433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601 := rfl
  have hBridge19 : (q11EdgeS004G032082P02LogP4 * (q11EdgeS004G032082P02LogY ^ 2)) = q11EdgeS004G032082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 4 q11EdgeS004G032082P02LogP4 q11EdgeS004G032082P02LogP5 q11EdgeS004G032082P02LogP4_exact hBridge19
theorem q11EdgeS004G032082P02LogP6_exact : (q11EdgeS004G032082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P02LogP6 := by
  have hBridge1 : q11EdgeS004G032082P02LogP6 = N3.frac (5336999805412875064244530342533580450467510855446579973411453496722276324739579913995169810518498677262275522033902442621859525131685749681) (1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721) := rfl
  have hBridge2 : q11EdgeS004G032082P02LogP5 = N3.frac (40372067355109878604836123319396557970999507979605845800534568222167436568619022345934423984034505450804073740315849) (433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601) := rfl
  have hBridge3 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hInt4 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge8 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge10 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge9.trans hBridge8
  have hInt11 : (433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40372067355109878604836123319396557970999507979605845800534568222167436568619022345934423984034505450804073740315849 : Int) * (132195355726249992108969 : Int) * (1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721 : Int) = (5336999805412875064244530342533580450467510855446579973411453496722276324739579913995169810518498677262275522033902442621859525131685749681 : Int) * 433903898318849406250384191149045752188476332771731922010464474922354086765602800783699122315063201209116048467474373094601 * 3368827009669570766814121 := rfl
  have hBridge15 : (q11EdgeS004G032082P02LogP5 * (q11EdgeS004G032082P02LogY ^ 2)) = N3.frac (5336999805412875064244530342533580450467510855446579973411453496722276324739579913995169810518498677262275522033902442621859525131685749681) (1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5336999805412875064244530342533580450467510855446579973411453496722276324739579913995169810518498677262275522033902442621859525131685749681 : Int) * 1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721 = (5336999805412875064244530342533580450467510855446579973411453496722276324739579913995169810518498677262275522033902442621859525131685749681 : Int) * 1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721 := rfl
  have hBridge19 : (q11EdgeS004G032082P02LogP5 * (q11EdgeS004G032082P02LogY ^ 2)) = q11EdgeS004G032082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02LogY ^ 2) 5 q11EdgeS004G032082P02LogP5 q11EdgeS004G032082P02LogP6 q11EdgeS004G032082P02LogP5_exact hBridge19
def q11EdgeS004G032082P02LogPositive : QI := ⟨((541400054229 : Rat) / 549755813888), ((270700027943 : Rat) / 274877906944)⟩
theorem q11EdgeS004G032082P02LogPositive_exact : logPos q11EdgeS004G032082P02LogArgument q11EdgeS004G032082P02LogK = q11EdgeS004G032082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082P02LogArgument q11EdgeS004G032082P02LogK q11EdgeS004G032082P02LogDown q11EdgeS004G032082P02LogUp q11EdgeS004G032082P02LogY q11EdgeS004G032082P02LogH0 q11EdgeS004G032082P02LogP6 q11EdgeS004G032082P02LogPositive
    q11EdgeS004G032082P02LogDown_exact q11EdgeS004G032082P02LogUp_exact q11EdgeS004G032082P02LogY_exact q11EdgeS004G032082P02LogH0_exact q11EdgeS004G032082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P02LogDown = N3.frac (735924835213) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G032082P02LogUp = N3.frac (367962417607) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G032082P02LogY = N3.frac (-363586792563) (1835436462989) := rfl
  have hBridge7 : q11EdgeS004G032082P02LogH0 = N3.frac (169291031153780814636926784066573192066720139500317312275486342343913658341345268283176912087201917392882455633858867278836332) (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385) := rfl
  have hBridge8 : q11EdgeS004G032082P02LogP6 = N3.frac (5336999805412875064244530342533580450467510855446579973411453496722276324739579913995169810518498677262275522033902442621859525131685749681) (1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (735924835213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735924835212 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1835436462989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1835436462988 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-363586792563 : Int) * 1 < (0 : Int) * 1835436462989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363586792562 rfl
  have hBridge16 : q11EdgeS004G032082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G032082P02LogY) = N3.frac (363586792563) (1835436462989) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-363586792563) (1835436462989))
  have hInt18 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-363586792563 : Int) * (169291031153780814636926784066573192066720139500317312275486342343913658341345268283176912087201917392882455633858867278836332 : Int) * (306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765 : Int) = (-61551983026886075604565452798231840766219332616276293090984946263736138500937156705637027077680370906221815169189894656528413722911798916 : Int) * 1835436462989 * 167053000852757021406397913592382614592563388117116789974028822845106323404757078301724162091299332465509678659977633641421385 := rfl
  have hBridge22 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0) = N3.frac (-61551983026886075604565452798231840766219332616276293090984946263736138500937156705637027077680370906221815169189894656528413722911798916) (306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61551983026886075604565452798231840766219332616276293090984946263736138500937156705637027077680370906221815169189894656528413722911798916 : Int) * (306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765 : Int) = (-123103966053772151209130905596463681532438665232552586181969892527472277001874313411274054155360741812443630338379789313056827445823597832 : Int) * 1 * 306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0)) = N3.frac (-123103966053772151209130905596463681532438665232552586181969892527472277001874313411274054155360741812443630338379789313056827445823597832) (306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2682944059632402942390423609721982754771482425208332415787493990440069281281540904112017479828956779721406429886098179345728303807429424853479779258402597555069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (363586792563 : Int) * (5336999805412875064244530342533580450467510855446579973411453496722276324739579913995169810518498677262275522033902442621859525131685749681 : Int) * (2682944059632402942390423609721982754771482425208332415787493990440069281281540904112017479828956779721406429886098179345728303807429424853479779258402597555069 : Int) = (1940462641159422370552911351958116251105802965770206351520540197961083282504255667185523186480949394043948854975093023258933049013379911927768890422403 : Int) * 1835436462989 * 1461747172257458939500896064554479002677185940943018881900608290433083747926121932633308931428765659194122075222842253283261469451119486132515660721 := rfl
  have hBridge32 : ((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) = N3.frac (1940462641159422370552911351958116251105802965770206351520540197961083282504255667185523186480949394043948854975093023258933049013379911927768890422403) (2682944059632402942390423609721982754771482425208332415787493990440069281281540904112017479828956779721406429886098179345728303807429424853479779258402597555069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1835436462989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-363586792563 : Int) * (-363586792563 : Int) * (3368827009669570766814121 : Int) = (132195355726249992108969 : Int) * 1835436462989 * 1835436462989 := rfl
  have hBridge37 : (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) = N3.frac (132195355726249992108969) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G032082P02LogY ^ 2) = (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogY) := pow_two q11EdgeS004G032082P02LogY
  have hBridge39 : (q11EdgeS004G032082P02LogY ^ 2) = N3.frac (132195355726249992108969) (3368827009669570766814121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3368827009669570766814121 - (132195355726249992108969 : Int) * 1) * (3368827009669570766814121 : Int) = (3236631653943320774705152 : Int) * 1 * 3368827009669570766814121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2)) = N3.frac (3236631653943320774705152) (3368827009669570766814121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2682944059632402942390423609721982754771482425208332415787493990440069281281540904112017479828956779721406429886098179345728303807429424853479779258402597555069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3368827009669570766814121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2577663276933049487935146902909894317783792200167975189880563684790199240845300041238071305207146145729111950701065979325000649345805648538325013472897168048128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3236631653943320774705152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1940462641159422370552911351958116251105802965770206351520540197961083282504255667185523186480949394043948854975093023258933049013379911927768890422403 : Int) * 3368827009669570766814121 * (2577663276933049487935146902909894317783792200167975189880563684790199240845300041238071305207146145729111950701065979325000649345805648538325013472897168048128 : Int) = (1940462641159422370552911351958116251105802965770206351520540197961083282504255667185523186480949394043948854975093023258933049013379911927768890422403 : Int) * 2682944059632402942390423609721982754771482425208332415787493990440069281281540904112017479828956779721406429886098179345728303807429424853479779258402597555069 * (3236631653943320774705152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2))) = N3.frac (1940462641159422370552911351958116251105802965770206351520540197961083282504255667185523186480949394043948854975093023258933049013379911927768890422403) (2577663276933049487935146902909894317783792200167975189880563684790199240845300041238071305207146145729111950701065979325000649345805648538325013472897168048128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2577663276933049487935146902909894317783792200167975189880563684790199240845300041238071305207146145729111950701065979325000649345805648538325013472897168048128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1288831638466524743967573451454947158891896100083987594940281842395099620422650020619035652603573072864555975350532989662500324672902824269162506736448584024064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1940462641159422370552911351958116251105802965770206351520540197961083282504255667185523186480949394043948854975093023258933049013379911927768890422403 : Int) * (1288831638466524743967573451454947158891896100083987594940281842395099620422650020619035652603573072864555975350532989662500324672902824269162506736448584024064 : Int) = (1940462641159422370552911351958116251105802965770206351520540197961083282504255667185523186480949394043948854975093023258933049013379911927768890422403 : Int) * 1 * 2577663276933049487935146902909894317783792200167975189880563684790199240845300041238071305207146145729111950701065979325000649345805648538325013472897168048128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2)))) = N3.frac (1940462641159422370552911351958116251105802965770206351520540197961083282504255667185523186480949394043948854975093023258933049013379911927768890422403) (1288831638466524743967573451454947158891896100083987594940281842395099620422650020619035652603573072864555975350532989662500324672902824269162506736448584024064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G032082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G032082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G032082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G032082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367962417607 : Int) * 1099511627776 - (735924835213 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G032082P02LogUp - q11EdgeS004G032082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735924835213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (735924835213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (735924835213 : Int) = (1 : Int) * 1099511627776 * (735924835213 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G032082P02LogUp - q11EdgeS004G032082P02LogDown) / q11EdgeS004G032082P02LogDown) = N3.frac (1) (735924835213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1288831638466524743967573451454947158891896100083987594940281842395099620422650020619035652603573072864555975350532989662500324672902824269162506736448584024064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-123103966053772151209130905596463681532438665232552586181969892527472277001874313411274054155360741812443630338379789313056827445823597832 : Int) * 1288831638466524743967573451454947158891896100083987594940281842395099620422650020619035652603573072864555975350532989662500324672902824269162506736448584024064 - (1940462641159422370552911351958116251105802965770206351520540197961083282504255667185523186480949394043948854975093023258933049013379911927768890422403 : Int) * 306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765) * (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 : Int) = (-199221097374879603486625808084401439612275085796722847910646823988591680684692434451665741159998453558293104848380585584815518694704563551777657920903204625840387 : Int) * 306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765 * 1288831638466524743967573451454947158891896100083987594940281842395099620422650020619035652603573072864555975350532989662500324672902824269162506736448584024064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2))))) = N3.frac (-199221097374879603486625808084401439612275085796722847910646823988591680684692434451665741159998453558293104848380585584815518694704563551777657920903204625840387) (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G032082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-199221097374879603486625808084401439612275085796722847910646823988591680684692434451665741159998453558293104848380585584815518694704563551777657920903204625840387 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640) * (47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000 : Int) = (46602098013701983460467278318641937136232790986129262521343595979633458667874932773971711522563636912803647674456468648666455129267944259752359063343093553662947798184514081901 : Int) * 496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2))))) + ((q11EdgeS004G032082P02LogK : Rat) * L2.lo)) = N3.frac (46602098013701983460467278318641937136232790986129262521343595979633458667874932773971711522563636912803647674456468648666455129267944259752359063343093553662947798184514081901) (47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1288831638466524743967573451454947158891896100083987594940281842395099620422650020619035652603573072864555975350532989662500324672902824269162506736448584024064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-123103966053772151209130905596463681532438665232552586181969892527472277001874313411274054155360741812443630338379789313056827445823597832 : Int) * 1288831638466524743967573451454947158891896100083987594940281842395099620422650020619035652603573072864555975350532989662500324672902824269162506736448584024064 + (1940462641159422370552911351958116251105802965770206351520540197961083282504255667185523186480949394043948854975093023258933049013379911927768890422403 : Int) * 306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765) * (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 : Int) = (-199221095880723369793870582758659698604525572445254564267587933317775728254658306923388877427145599967962071434539967253993890785326115811475125736521159000590077 : Int) * 306615169016882748159193944859111992820950522428458873478557039773161230037665279614878315009174164071751861434815321084660523206905619765 * 1288831638466524743967573451454947158891896100083987594940281842395099620422650020619035652603573072864555975350532989662500324672902824269162506736448584024064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2))))) = N3.frac (-199221095880723369793870582758659698604525572445254564267587933317775728254658306923388877427145599967962071434539967253993890785326115811475125736521159000590077) (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735924835213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-199221095880723369793870582758659698604525572445254564267587933317775728254658306923388877427145599967962071434539967253993890785326115811475125736521159000590077 : Int) * 735924835213 + (1 : Int) * 496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640) * (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 : Int) = (-199221095880049115906697450534552003400741322416829671197526188492804769282193001967716861952385613874914269079515935283541587200118637439923940493257524463404797 : Int) * 496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 * 735924835213 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2))))) + ((q11EdgeS004G032082P02LogUp - q11EdgeS004G032082P02LogDown) / q11EdgeS004G032082P02LogDown)) = N3.frac (-199221095880049115906697450534552003400741322416829671197526188492804769282193001967716861952385613874914269079515935283541587200118637439923940493257524463404797) (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G032082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-199221095880049115906697450534552003400741322416829671197526188492804769282193001967716861952385613874914269079515935283541587200118637439923940493257524463404797 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640) * (47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000 : Int) = (46602098156260127799162876721758989239693941626379800968291399047112743130861254175815078709619060668378397928264433123094597638309333392623399662941388320768321670005637720979 : Int) * 496200180809612026427515778810154656173379998532335224052008509322113353862720257938328726252375633052854050509955201020062624999067587343627565093532704849264640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2))))) + ((q11EdgeS004G032082P02LogUp - q11EdgeS004G032082P02LogDown) / q11EdgeS004G032082P02LogDown)) + ((q11EdgeS004G032082P02LogK : Rat) * L2.hi)) = N3.frac (46602098156260127799162876721758989239693941626379800968291399047112743130861254175815078709619060668378397928264433123094597638309333392623399662941388320768321670005637720979) (47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1082800108458 : Int) * 47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000 ≤ (46602098013701983460467278318641937136232790986129262521343595979633458667874932773971711522563636912803647674456468648666455129267944259752359063343093553662947798184514081901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38465869363965542781502538269262399124827942026173850176365710508502106507912612918176762822074516062653830183236338397885198900762545377027055590013298728370215786562690482176 rfl
  have hInt115 : (46602098013701983460467278318641937136232790986129262521343595979633458667874932773971711522563636912803647674456468648666455129267944259752359063343093553662947798184514081901 : Int) * 1099511627776 < ((1082800108458 : Int)+1) * 47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8855467459460897116751453697953582947370925631710292132061004324005346825247812071364169475858645964023687756326955156426803757992526963330492655753598935629784213437309517823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2))))) + ((q11EdgeS004G032082P02LogK : Rat) * L2.lo))) = N3.frac (1082800108458) 1099511627776 := root129_rdn_cert (1082800108458 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1082800111772 : Int)-1) * 47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000 < (46602098156260127799162876721758989239693941626379800968291399047112743130861254175815078709619060668378397928264433123094597638309333392623399662941388320768321670005637720979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7214307917326624643643341421888297969793503720060351989893499469145480310531485397243309590961527689101058201712089822418953284482879727773848458173783419473445690567194312703 rfl
  have hInt119 : (46602098156260127799162876721758989239693941626379800968291399047112743130861254175815078709619060668378397928264433123094597638309333392623399662941388320768321670005637720979 : Int) * 1099511627776 ≤ (1082800111772 : Int) * 47321336823426439898253991967215982072198867657884142308426714832507453333160424989540932297933162026677517939563293554312002658755072340357548245766897664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40107028906099815254610650545327684102405363937823790318533215363361973022628939592297622706971634337576459737851203731893049374272192612583699787593114244526554309432805687296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2))))) + ((q11EdgeS004G032082P02LogUp - q11EdgeS004G032082P02LogDown) / q11EdgeS004G032082P02LogDown)) + ((q11EdgeS004G032082P02LogK : Rat) * L2.hi))) = N3.frac (1082800111772) 1099511627776 := root129_rup_cert (1082800111772 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G032082P02LogPositive.lo = N3.frac (541400054229) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G032082P02LogPositive.hi = N3.frac (270700027943) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1082800108458 : Int) * 549755813888 = (541400054229 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2))))) + ((q11EdgeS004G032082P02LogK : Rat) * L2.lo))) = q11EdgeS004G032082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1082800111772 : Int) * 274877906944 = (270700027943 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G032082P02LogY * q11EdgeS004G032082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P02LogY) * q11EdgeS004G032082P02LogP6) / ((1 : Rat) - (q11EdgeS004G032082P02LogY ^ 2))))) + ((q11EdgeS004G032082P02LogUp - q11EdgeS004G032082P02LogDown) / q11EdgeS004G032082P02LogDown)) + ((q11EdgeS004G032082P02LogK : Rat) * L2.hi))) = q11EdgeS004G032082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G032082P02LogValue : QI := ⟨((541400054229 : Rat) / 549755813888), ((270700027943 : Rat) / 274877906944)⟩
theorem q11EdgeS004G032082P02LogValue_exact : logI q11EdgeS004G032082P02LogArgument = q11EdgeS004G032082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082P02LogArgument q11EdgeS004G032082P02LogK q11EdgeS004G032082P02LogPositive q11EdgeS004G032082P02LogValue q11EdgeS004G032082P02LogK_exact q11EdgeS004G032082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P02LogArgument = N3.frac (437939384921954902874713601584754320680761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (437939384921954902874713601584754320680761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437939384921954902874713601584754320680760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P02LogPositive.lo = N3.frac (541400054229) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G032082P02LogPositive.hi = N3.frac (270700027943) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G032082P02LogValue.lo = N3.frac (541400054229) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G032082P02LogValue.hi = N3.frac (270700027943) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541400054229 : Int) * 549755813888 = (541400054229 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G032082P02LogPositive.lo = q11EdgeS004G032082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (270700027943 : Int) * 274877906944 = (270700027943 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G032082P02LogPositive.hi = q11EdgeS004G032082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082P02AtanMagnitude : Rat := ((535966925489587802069 : Rat) / 388173723612500000000)
def q11EdgeS004G032082P02AtanReduced : Rat := ((388173723612500000000 : Rat) / 535966925489587802069)
def q11EdgeS004G032082P02AtanRatio : Rat := ((-55205882018763406207 : Rat) / 3308388872795851208276)
def q11EdgeS004G032082P02AtanDown : Rat := ((-9173575347 : Rat) / 549755813888)
def q11EdgeS004G032082P02AtanUp : Rat := ((-18347150693 : Rat) / 1099511627776)
def q11EdgeS004G032082P02AtanIndex : Nat := 3
theorem q11EdgeS004G032082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082P02AtanArgument = q11EdgeS004G032082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082P02AtanArgument = N3.frac (535966925489587802069) (388173723612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (0 : Int) * 388173723612500000000 ≤ (535966925489587802069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535966925489587802069 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P02AtanMagnitude = N3.frac (535966925489587802069) (388173723612500000000) := rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (535966925489587802069 : Int) * 388173723612500000000 = (535966925489587802069 : Int) * 388173723612500000000 := rfl
  have hBridge11 : q11EdgeS004G032082P02AtanArgument = q11EdgeS004G032082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082P02AtanMagnitude = q11EdgeS004G032082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G032082P02AtanMagnitude = N3.frac (535966925489587802069) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (1 : Int) * 388173723612500000000 < (535966925489587802069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147793201877087802068 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (535966925489587802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (535966925489587802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 388173723612500000000 * (535966925489587802069 : Int) = (388173723612500000000 : Int) * 1 * (535966925489587802069 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082P02AtanMagnitude) = N3.frac (388173723612500000000) (535966925489587802069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082P02AtanReduced = N3.frac (388173723612500000000) (535966925489587802069) := rfl
  have hInt14 : (535966925489587802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (535966925489587802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (388173723612500000000 : Int) * 535966925489587802069 = (388173723612500000000 : Int) * 535966925489587802069 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082P02AtanMagnitude) = q11EdgeS004G032082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082P02AtanIndex_exact : atIdx q11EdgeS004G032082P02AtanReduced = q11EdgeS004G032082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G032082P02AtanReduced = N3.frac (388173723612500000000) (535966925489587802069) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (535966925489587802069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535966925489587802068 rfl
  have hInt12 : (1 : Int) * 535966925489587802069 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2569422863410412197931 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (535966925489587802069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535966925489587802068 rfl
  have hInt24 : (3 : Int) * 535966925489587802069 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1497489012431236593793 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (535966925489587802069 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535966925489587802068 rfl
  have hInt36 : (5 : Int) * 535966925489587802069 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425555161452060989655 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G032082P02AtanIndex]
theorem q11EdgeS004G032082P02AtanRatio_exact : (q11EdgeS004G032082P02AtanReduced - (q11EdgeS004G032082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082P02AtanReduced * ((q11EdgeS004G032082P02AtanIndex : Rat) / 4)) = q11EdgeS004G032082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G032082P02AtanReduced = N3.frac (388173723612500000000) (535966925489587802069) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G032082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G032082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (535966925489587802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2143867701958351208276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((388173723612500000000 : Int) * 4 - (3 : Int) * 535966925489587802069) * (2143867701958351208276 : Int) = (-55205882018763406207 : Int) * 535966925489587802069 * 4 := rfl
  have hBridge16 : (q11EdgeS004G032082P02AtanReduced - ((q11EdgeS004G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-55205882018763406207) (2143867701958351208276) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (535966925489587802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (535966925489587802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388173723612500000000 : Int) * (3 : Int) * (535966925489587802069 : Int) = (291130292709375000000 : Int) * 535966925489587802069 * 4 := rfl
  have hBridge22 : (q11EdgeS004G032082P02AtanReduced * ((q11EdgeS004G032082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (291130292709375000000) (535966925489587802069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (535966925489587802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (535966925489587802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 535966925489587802069 + (291130292709375000000 : Int) * 1) * (535966925489587802069 : Int) = (827097218198962802069 : Int) * 1 * 535966925489587802069 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082P02AtanReduced * ((q11EdgeS004G032082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (827097218198962802069) (535966925489587802069) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2143867701958351208276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (535966925489587802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3308388872795851208276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (827097218198962802069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-55205882018763406207 : Int) * 535966925489587802069 * (3308388872795851208276 : Int) = (-55205882018763406207 : Int) * 2143867701958351208276 * (827097218198962802069 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P02AtanReduced - ((q11EdgeS004G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P02AtanReduced * ((q11EdgeS004G032082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-55205882018763406207) (3308388872795851208276) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082P02AtanRatio = N3.frac (-55205882018763406207) (3308388872795851208276) := rfl
  have hInt35 : (3308388872795851208276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3308388872795851208276 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-55205882018763406207 : Int) * 3308388872795851208276 = (-55205882018763406207 : Int) * 3308388872795851208276 := rfl
  have hBridge38 : ((q11EdgeS004G032082P02AtanReduced - ((q11EdgeS004G032082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P02AtanReduced * ((q11EdgeS004G032082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082P02AtanDown_exact : rdn q11EdgeS004G032082P02AtanRatio = q11EdgeS004G032082P02AtanDown := by
  have hBridge1 : q11EdgeS004G032082P02AtanRatio = N3.frac (-55205882018763406207) (3308388872795851208276) := rfl
  have hInt2 : 0 < (3308388872795851208276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-18347150694 : Int) * 3308388872795851208276 ≤ (-55205882018763406207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2277917482960879937912 rfl
  have hInt4 : (-55205882018763406207 : Int) * 1099511627776 < ((-18347150694 : Int)+1) * 3308388872795851208276 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030471389834971270363 rfl
  have hBridge5 : (rdn q11EdgeS004G032082P02AtanRatio) = N3.frac (-18347150694) 1099511627776 := root129_rdn_cert (-18347150694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18347150694 : Int) * 549755813888 = (-9173575347 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082P02AtanRatio) = q11EdgeS004G032082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082P02AtanUp_exact : rup q11EdgeS004G032082P02AtanRatio = q11EdgeS004G032082P02AtanUp := by
  have hBridge1 : q11EdgeS004G032082P02AtanRatio = N3.frac (-55205882018763406207) (3308388872795851208276) := rfl
  have hInt2 : 0 < (3308388872795851208276 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-18347150693 : Int)-1) * 3308388872795851208276 < (-55205882018763406207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2277917482960879937911 rfl
  have hInt4 : (-55205882018763406207 : Int) * 1099511627776 ≤ (-18347150693 : Int) * 3308388872795851208276 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1030471389834971270364 rfl
  have hBridge5 : (rup q11EdgeS004G032082P02AtanRatio) = N3.frac (-18347150693) 1099511627776 := root129_rup_cert (-18347150693 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P02AtanUp = N3.frac (-18347150693) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18347150693 : Int) * 1099511627776 = (-18347150693 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082P02AtanRatio) = q11EdgeS004G032082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082P02AtanH0 : Rat := ((970775337233243548724248643775479512864484420657655083679931429963271167344198621065575142581254630109984909264040242693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G032082P02AtanH1 : Rat := ((3211787688828961308699930393744949645556402506287510872730246881322289040973617916779409053933449 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G032082P02AtanH2 : Rat := ((2125315181636998754833383794320581104625045429522346301235598082258442293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G032082P02AtanH3 : Rat := ((1004564822106666777727505325099343600223821507575 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G032082P02AtanH4 : Rat := ((3323788613578406454908303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G032082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P02AtanP1 : Rat := ((84154484647086170409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G032082P02AtanP2 : Rat := ((7081977286216661967331439846585387227281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G032082P02AtanP3 : Rat := ((595980148803933061124664469954213699602907974125605179727929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G032082P02AtanP4 : Rat := ((50154402282488716058809604462474003913553711910875300064717441483315737150652961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G032082P02AtanP5 : Rat := ((4220717876865480237879667794034083741649433374282714995626610331855389537100163016245998027266431049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G032082P02AtanP6 : Rat := ((355192337768358194148649521276581166697945600108282325745416442949579532047679710097137294281861750386177346218462629041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G032082P02AtanH6_exact : hsum (-q11EdgeS004G032082P02AtanDown ^ 2) 6 0 = q11EdgeS004G032082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge8 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (-84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082P02AtanH5_exact : hsum (-q11EdgeS004G032082P02AtanDown ^ 2) 5 1 = q11EdgeS004G032082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge8 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (-84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-84154484647086170409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH6)) = q11EdgeS004G032082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P02AtanDown ^ 2) 5 0 q11EdgeS004G032082P02AtanH6 q11EdgeS004G032082P02AtanH5 q11EdgeS004G032082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0b7e123b68a52cfa : q11EdgeS004G032082P02AtanH4 = N3.frac (3323788613578406454908303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanH4_exact : hsum (-q11EdgeS004G032082P02AtanDown ^ 2) 4 2 = q11EdgeS004G032082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge8 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (-84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P02AtanH4 = N3.frac (3323788613578406454908303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b7e123b68a52cfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-84154484647086170409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-84154484647086170409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH5) = N3.frac (-84154484647086170409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-84154484647086170409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323788613578406454908303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH5)) = N3.frac (3323788613578406454908303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323788613578406454908303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323788613578406454908303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH5)) = q11EdgeS004G032082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P02AtanDown ^ 2) 4 1 q11EdgeS004G032082P02AtanH5 q11EdgeS004G032082P02AtanH4 q11EdgeS004G032082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_740cb6694d9cc3ce : q11EdgeS004G032082P02AtanH3 = N3.frac (1004564822106666777727505325099343600223821507575) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanH3_exact : hsum (-q11EdgeS004G032082P02AtanDown ^ 2) 3 3 = q11EdgeS004G032082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge8 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (-84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P02AtanH3 = N3.frac (1004564822106666777727505325099343600223821507575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_740cb6694d9cc3ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P02AtanH4 = N3.frac (3323788613578406454908303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b7e123b68a52cfa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-84154484647086170409 : Int) * (3323788613578406454908303 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-31079079761282648218285341871567969947445103 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH4) = N3.frac (-31079079761282648218285341871567969947445103) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-31079079761282648218285341871567969947445103 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004564822106666777727505325099343600223821507575 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH4)) = N3.frac (1004564822106666777727505325099343600223821507575) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004564822106666777727505325099343600223821507575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004564822106666777727505325099343600223821507575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH4)) = q11EdgeS004G032082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P02AtanDown ^ 2) 3 2 q11EdgeS004G032082P02AtanH4 q11EdgeS004G032082P02AtanH3 q11EdgeS004G032082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e02dbc6ce94e30f : q11EdgeS004G032082P02AtanH2 = N3.frac (2125315181636998754833383794320581104625045429522346301235598082258442293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanH2_exact : hsum (-q11EdgeS004G032082P02AtanDown ^ 2) 2 4 = q11EdgeS004G032082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge8 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (-84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P02AtanH2 = N3.frac (2125315181636998754833383794320581104625045429522346301235598082258442293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2e02dbc6ce94e30f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P02AtanH3 = N3.frac (1004564822106666777727505325099343600223821507575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_740cb6694d9cc3ce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-84154484647086170409 : Int) * (1004564822106666777727505325099343600223821507575 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-84538634898978339304202252148546945979226781226551550891875734348175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH3) = N3.frac (-84538634898978339304202252148546945979226781226551550891875734348175) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-84538634898978339304202252148546945979226781226551550891875734348175 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125315181636998754833383794320581104625045429522346301235598082258442293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH3)) = N3.frac (2125315181636998754833383794320581104625045429522346301235598082258442293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125315181636998754833383794320581104625045429522346301235598082258442293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125315181636998754833383794320581104625045429522346301235598082258442293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH3)) = q11EdgeS004G032082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P02AtanDown ^ 2) 2 3 q11EdgeS004G032082P02AtanH3 q11EdgeS004G032082P02AtanH2 q11EdgeS004G032082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64e86cfe819f603b : q11EdgeS004G032082P02AtanH1 = N3.frac (3211787688828961308699930393744949645556402506287510872730246881322289040973617916779409053933449) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanH1_exact : hsum (-q11EdgeS004G032082P02AtanDown ^ 2) 1 5 = q11EdgeS004G032082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge8 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (-84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P02AtanH1 = N3.frac (3211787688828961308699930393744949645556402506287510872730246881322289040973617916779409053933449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64e86cfe819f603b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P02AtanH2 = N3.frac (2125315181636998754833383794320581104625045429522346301235598082258442293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2e02dbc6ce94e30f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-84154484647086170409 : Int) * (2125315181636998754833383794320581104625045429522346301235598082258442293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-178854803823289967319239683034446431773697262641319024307053897198697833724511801187090707837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH2) = N3.frac (-178854803823289967319239683034446431773697262641319024307053897198697833724511801187090707837) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-178854803823289967319239683034446431773697262641319024307053897198697833724511801187090707837 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211787688828961308699930393744949645556402506287510872730246881322289040973617916779409053933449 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH2)) = N3.frac (3211787688828961308699930393744949645556402506287510872730246881322289040973617916779409053933449) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211787688828961308699930393744949645556402506287510872730246881322289040973617916779409053933449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211787688828961308699930393744949645556402506287510872730246881322289040973617916779409053933449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH2)) = q11EdgeS004G032082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P02AtanDown ^ 2) 1 4 q11EdgeS004G032082P02AtanH2 q11EdgeS004G032082P02AtanH1 q11EdgeS004G032082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2d694301b37ceebd : q11EdgeS004G032082P02AtanH0 = N3.frac (970775337233243548724248643775479512864484420657655083679931429963271167344198621065575142581254630109984909264040242693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanH0_exact : hsum (-q11EdgeS004G032082P02AtanDown ^ 2) 0 6 = q11EdgeS004G032082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge8 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (-84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P02AtanH0 = N3.frac (970775337233243548724248643775479512864484420657655083679931429963271167344198621065575142581254630109984909264040242693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d694301b37ceebd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P02AtanH1 = N3.frac (3211787688828961308699930393744949645556402506287510872730246881322289040973617916779409053933449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64e86cfe819f603b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-84154484647086170409 : Int) * (3211787688828961308699930393744949645556402506287510872730246881322289040973617916779409053933449 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-90095445916419066306904292059131292680354966613522218314519517343417105492648399672377939109691279490404417119703547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH1) = N3.frac (-90095445916419066306904292059131292680354966613522218314519517343417105492648399672377939109691279490404417119703547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-90095445916419066306904292059131292680354966613522218314519517343417105492648399672377939109691279490404417119703547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970775337233243548724248643775479512864484420657655083679931429963271167344198621065575142581254630109984909264040242693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH1)) = N3.frac (970775337233243548724248643775479512864484420657655083679931429963271167344198621065575142581254630109984909264040242693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970775337233243548724248643775479512864484420657655083679931429963271167344198621065575142581254630109984909264040242693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970775337233243548724248643775479512864484420657655083679931429963271167344198621065575142581254630109984909264040242693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P02AtanDown ^ 2)) * q11EdgeS004G032082P02AtanH1)) = q11EdgeS004G032082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P02AtanDown ^ 2) 0 5 q11EdgeS004G032082P02AtanH1 q11EdgeS004G032082P02AtanH0 q11EdgeS004G032082P02AtanH1_exact hBridge33
theorem q11EdgeS004G032082P02AtanP0_exact : (q11EdgeS004G032082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G032082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_da8760d3cb179dcb : q11EdgeS004G032082P02AtanP1 = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanP1_exact : (q11EdgeS004G032082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G032082P02AtanP1 = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da8760d3cb179dcb
  have hBridge2 : q11EdgeS004G032082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge10 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (84154484647086170409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P02AtanP0 * (q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84154484647086170409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (84154484647086170409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P02AtanP0 * (q11EdgeS004G032082P02AtanDown ^ 2)) = q11EdgeS004G032082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02AtanDown ^ 2) 0 q11EdgeS004G032082P02AtanP0 q11EdgeS004G032082P02AtanP1 q11EdgeS004G032082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49b3c17130408dd3 : q11EdgeS004G032082P02AtanP2 = N3.frac (7081977286216661967331439846585387227281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanP2_exact : (q11EdgeS004G032082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G032082P02AtanP2 = N3.frac (7081977286216661967331439846585387227281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49b3c17130408dd3
  have hBridge2 : q11EdgeS004G032082P02AtanP1 = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da8760d3cb179dcb
  have hBridge3 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge10 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84154484647086170409 : Int) * (84154484647086170409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7081977286216661967331439846585387227281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P02AtanP1 * (q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (7081977286216661967331439846585387227281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7081977286216661967331439846585387227281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7081977286216661967331439846585387227281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P02AtanP1 * (q11EdgeS004G032082P02AtanDown ^ 2)) = q11EdgeS004G032082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02AtanDown ^ 2) 1 q11EdgeS004G032082P02AtanP1 q11EdgeS004G032082P02AtanP2 q11EdgeS004G032082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_28d053e4322a89ba : q11EdgeS004G032082P02AtanP3 = N3.frac (595980148803933061124664469954213699602907974125605179727929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanP3_exact : (q11EdgeS004G032082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G032082P02AtanP3 = N3.frac (595980148803933061124664469954213699602907974125605179727929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28d053e4322a89ba
  have hBridge2 : q11EdgeS004G032082P02AtanP2 = N3.frac (7081977286216661967331439846585387227281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49b3c17130408dd3
  have hBridge3 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge10 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7081977286216661967331439846585387227281 : Int) * (84154484647086170409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (595980148803933061124664469954213699602907974125605179727929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P02AtanP2 * (q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (595980148803933061124664469954213699602907974125605179727929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (595980148803933061124664469954213699602907974125605179727929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (595980148803933061124664469954213699602907974125605179727929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P02AtanP2 * (q11EdgeS004G032082P02AtanDown ^ 2)) = q11EdgeS004G032082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02AtanDown ^ 2) 2 q11EdgeS004G032082P02AtanP2 q11EdgeS004G032082P02AtanP3 q11EdgeS004G032082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4e83fbfae815bc9b : q11EdgeS004G032082P02AtanP4 = N3.frac (50154402282488716058809604462474003913553711910875300064717441483315737150652961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanP4_exact : (q11EdgeS004G032082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G032082P02AtanP4 = N3.frac (50154402282488716058809604462474003913553711910875300064717441483315737150652961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4e83fbfae815bc9b
  have hBridge2 : q11EdgeS004G032082P02AtanP3 = N3.frac (595980148803933061124664469954213699602907974125605179727929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_28d053e4322a89ba
  have hBridge3 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge10 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (595980148803933061124664469954213699602907974125605179727929 : Int) * (84154484647086170409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (50154402282488716058809604462474003913553711910875300064717441483315737150652961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P02AtanP3 * (q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (50154402282488716058809604462474003913553711910875300064717441483315737150652961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50154402282488716058809604462474003913553711910875300064717441483315737150652961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (50154402282488716058809604462474003913553711910875300064717441483315737150652961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P02AtanP3 * (q11EdgeS004G032082P02AtanDown ^ 2)) = q11EdgeS004G032082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02AtanDown ^ 2) 3 q11EdgeS004G032082P02AtanP3 q11EdgeS004G032082P02AtanP4 q11EdgeS004G032082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1e38e6f1135b2745 : q11EdgeS004G032082P02AtanP5 = N3.frac (4220717876865480237879667794034083741649433374282714995626610331855389537100163016245998027266431049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanP5_exact : (q11EdgeS004G032082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G032082P02AtanP5 = N3.frac (4220717876865480237879667794034083741649433374282714995626610331855389537100163016245998027266431049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e38e6f1135b2745
  have hBridge2 : q11EdgeS004G032082P02AtanP4 = N3.frac (50154402282488716058809604462474003913553711910875300064717441483315737150652961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4e83fbfae815bc9b
  have hBridge3 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge10 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50154402282488716058809604462474003913553711910875300064717441483315737150652961 : Int) * (84154484647086170409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4220717876865480237879667794034083741649433374282714995626610331855389537100163016245998027266431049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P02AtanP4 * (q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (4220717876865480237879667794034083741649433374282714995626610331855389537100163016245998027266431049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4220717876865480237879667794034083741649433374282714995626610331855389537100163016245998027266431049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4220717876865480237879667794034083741649433374282714995626610331855389537100163016245998027266431049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P02AtanP4 * (q11EdgeS004G032082P02AtanDown ^ 2)) = q11EdgeS004G032082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02AtanDown ^ 2) 4 q11EdgeS004G032082P02AtanP4 q11EdgeS004G032082P02AtanP5 q11EdgeS004G032082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_467bfbd1bbbed40f : q11EdgeS004G032082P02AtanP6 = N3.frac (355192337768358194148649521276581166697945600108282325745416442949579532047679710097137294281861750386177346218462629041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanP6_exact : (q11EdgeS004G032082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G032082P02AtanP6 = N3.frac (355192337768358194148649521276581166697945600108282325745416442949579532047679710097137294281861750386177346218462629041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_467bfbd1bbbed40f
  have hBridge2 : q11EdgeS004G032082P02AtanP5 = N3.frac (4220717876865480237879667794034083741649433374282714995626610331855389537100163016245998027266431049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1e38e6f1135b2745
  have hBridge3 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9173575347 : Int) * (-9173575347 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84154484647086170409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P02AtanDown ^ 2) = (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanDown) := pow_two q11EdgeS004G032082P02AtanDown
  have hBridge10 : (q11EdgeS004G032082P02AtanDown ^ 2) = N3.frac (84154484647086170409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4220717876865480237879667794034083741649433374282714995626610331855389537100163016245998027266431049 : Int) * (84154484647086170409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (355192337768358194148649521276581166697945600108282325745416442949579532047679710097137294281861750386177346218462629041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P02AtanP5 * (q11EdgeS004G032082P02AtanDown ^ 2)) = N3.frac (355192337768358194148649521276581166697945600108282325745416442949579532047679710097137294281861750386177346218462629041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355192337768358194148649521276581166697945600108282325745416442949579532047679710097137294281861750386177346218462629041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (355192337768358194148649521276581166697945600108282325745416442949579532047679710097137294281861750386177346218462629041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P02AtanP5 * (q11EdgeS004G032082P02AtanDown ^ 2)) = q11EdgeS004G032082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P02AtanDown ^ 2) 5 q11EdgeS004G032082P02AtanP5 q11EdgeS004G032082P02AtanP6 q11EdgeS004G032082P02AtanP5_exact hBridge19
def q11EdgeS004G032082P02AtanSeries : QI := ⟨((-34989713055901298758202449875227502436702732047995456120809723682187713502284025860897816022693865352896284274813442831863332870082766509460790101541194307 : Rat) / (5005 * 2 ^ 507)), ((-34989713053994029288677047716910361181400440742858581330982366589399880171235230749137344349752940413562046436791798176231757153931913007634872462746514877 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G032082P02AtanShifted : QI := ⟨((125358001069979212318159920392754498418801228522337914139808712137338645354006613926042692000614111103876328612943291987338976502047035720258738555162880304823887883863853 : Rat) / (477313995361328125 * 2 ^ 507)), ((125358001070161103709115126988877213947566672434129954765448000720442288996220756810661220254958060960269633055346066025164438820607667814233544633313461230594235897542867 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G032082P02AtanPositive : QI := ⟨((188788225308697632862783861561814496894032622459695003973264324673880317804244489128583109547829039618705475804216828593029859349147813080502563385059679830379680656983853 : Rat) / (477313995361328125 * 2 ^ 507)), ((188788225308879524254739026653574431054354219596134391629961004214042405005501837170508836877551736798535716697552900379057237430285254143923239358779850379699339539839187 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G032082P02AtanValue : QI := ⟨((1037917322667 : Rat) / 1099511627776), ((1037917322669 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fd9733a0e35e17c9 : q11EdgeS004G032082P02AtanSeries.lo = N3.frac (-34989713055901298758202449875227502436702732047995456120809723682187713502284025860897816022693865352896284274813442831863332870082766509460790101541194307) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db1520b37fcd6e4f : q11EdgeS004G032082P02AtanSeries.hi = N3.frac (-34989713053994029288677047716910361181400440742858581330982366589399880171235230749137344349752940413562046436791798176231757153931913007634872462746514877) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanSeries_exact : atser q11EdgeS004G032082P02AtanRatio = q11EdgeS004G032082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082P02AtanRatio q11EdgeS004G032082P02AtanDown q11EdgeS004G032082P02AtanUp q11EdgeS004G032082P02AtanH0 q11EdgeS004G032082P02AtanP6 q11EdgeS004G032082P02AtanSeries
    q11EdgeS004G032082P02AtanDown_exact q11EdgeS004G032082P02AtanUp_exact q11EdgeS004G032082P02AtanH0_exact q11EdgeS004G032082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P02AtanDown = N3.frac (-9173575347) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G032082P02AtanUp = N3.frac (-18347150693) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082P02AtanH0 = N3.frac (970775337233243548724248643775479512864484420657655083679931429963271167344198621065575142581254630109984909264040242693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d694301b37ceebd
  have hBridge7 : q11EdgeS004G032082P02AtanP6 = N3.frac (355192337768358194148649521276581166697945600108282325745416442949579532047679710097137294281861750386177346218462629041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_467bfbd1bbbed40f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9173575347 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9173575346 rfl
  have hBridge11 : q11EdgeS004G032082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-9173575347 : Int) * (970775337233243548724248643775479512864484420657655083679931429963271167344198621065575142581254630109984909264040242693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-8905480701118494207423560659636923862317203633210642202475441004561521496224651933678554998359407419106561462166631483984401689471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanH0) = N3.frac (-8905480701118494207423560659636923862317203633210642202475441004561521496224651933678554998359407419106561462166631483984401689471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G032082P02AtanDown) = N3.frac (9173575347) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9173575347) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9173575347 : Int) * (355192337768358194148649521276581166697945600108282325745416442949579532047679710097137294281861750386177346218462629041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3258383673195107726507490901726196959264771152700459273973975679290694759208391017099205658098371022604904232839572450011323852227 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G032082P02AtanDown) * q11EdgeS004G032082P02AtanP6) = N3.frac (3258383673195107726507490901726196959264771152700459273973975679290694759208391017099205658098371022604904232839572450011323852227) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3258383673195107726507490901726196959264771152700459273973975679290694759208391017099205658098371022604904232839572450011323852227 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3258383673195107726507490901726196959264771152700459273973975679290694759208391017099205658098371022604904232839572450011323852227 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G032082P02AtanDown) * q11EdgeS004G032082P02AtanP6) / (13 : Rat)) = N3.frac (3258383673195107726507490901726196959264771152700459273973975679290694759208391017099205658098371022604904232839572450011323852227) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-8905480701118494207423560659636923862317203633210642202475441004561521496224651933678554998359407419106561462166631483984401689471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3258383673195107726507490901726196959264771152700459273973975679290694759208391017099205658098371022604904232839572450011323852227 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-34989713055901298758202449875227502436702732047995456120809723682187713502284025860897816022693865352896284274813442831863332870082766509460790101541194307 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanH0) - (((-q11EdgeS004G032082P02AtanDown) * q11EdgeS004G032082P02AtanP6) / (13 : Rat))) = N3.frac (-34989713055901298758202449875227502436702732047995456120809723682187713502284025860897816022693865352896284274813442831863332870082766509460790101541194307) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-8905480701118494207423560659636923862317203633210642202475441004561521496224651933678554998359407419106561462166631483984401689471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3258383673195107726507490901726196959264771152700459273973975679290694759208391017099205658098371022604904232839572450011323852227 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-34989713055901298758199940919799142203753321280001126949151089808400134148643065899624762187729274891813117886456707086175927093823480038674281382174979517 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanH0) + (((-q11EdgeS004G032082P02AtanDown) * q11EdgeS004G032082P02AtanP6) / (13 : Rat))) = N3.frac (-34989713055901298758199940919799142203753321280001126949151089808400134148643065899624762187729274891813117886456707086175927093823480038674281382174979517) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-18347150693 : Int) * 549755813888 - (-9173575347 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G032082P02AtanUp - q11EdgeS004G032082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-34989713055901298758199940919799142203753321280001126949151089808400134148643065899624762187729274891813117886456707086175927093823480038674281382174979517 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-34989713053994029288677047716910361181400440742858581330982366589399880171235230749137344349752940413562046436791798176231757153931913007634872462746514877 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanH0) + (((-q11EdgeS004G032082P02AtanDown) * q11EdgeS004G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P02AtanUp - q11EdgeS004G032082P02AtanDown)) = N3.frac (-34989713053994029288677047716910361181400440742858581330982366589399880171235230749137344349752940413562046436791798176231757153931913007634872462746514877) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G032082P02AtanSeries.lo = N3.frac (-34989713055901298758202449875227502436702732047995456120809723682187713502284025860897816022693865352896284274813442831863332870082766509460790101541194307) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fd9733a0e35e17c9
  have hBridge53 : q11EdgeS004G032082P02AtanSeries.hi = N3.frac (-34989713053994029288677047716910361181400440742858581330982366589399880171235230749137344349752940413562046436791798176231757153931913007634872462746514877) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db1520b37fcd6e4f
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-34989713055901298758202449875227502436702732047995456120809723682187713502284025860897816022693865352896284274813442831863332870082766509460790101541194307 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-34989713055901298758202449875227502436702732047995456120809723682187713502284025860897816022693865352896284274813442831863332870082766509460790101541194307 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanH0) - (((-q11EdgeS004G032082P02AtanDown) * q11EdgeS004G032082P02AtanP6) / (13 : Rat))) = q11EdgeS004G032082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-34989713053994029288677047716910361181400440742858581330982366589399880171235230749137344349752940413562046436791798176231757153931913007634872462746514877 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-34989713053994029288677047716910361181400440742858581330982366589399880171235230749137344349752940413562046436791798176231757153931913007634872462746514877 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G032082P02AtanDown * q11EdgeS004G032082P02AtanH0) + (((-q11EdgeS004G032082P02AtanDown) * q11EdgeS004G032082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P02AtanUp - q11EdgeS004G032082P02AtanDown)) = q11EdgeS004G032082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_452e07765d2deae5 : q11EdgeS004G032082P02AtanShifted.lo = N3.frac (125358001069979212318159920392754498418801228522337914139808712137338645354006613926042692000614111103876328612943291987338976502047035720258738555162880304823887883863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f500307709ce02c : q11EdgeS004G032082P02AtanShifted.hi = N3.frac (125358001070161103709115126988877213947566672434129954765448000720442288996220756810661220254958060960269633055346066025164438820607667814233544633313461230594235897542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanShifted_exact : atanS q11EdgeS004G032082P02AtanReduced = q11EdgeS004G032082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082P02AtanReduced q11EdgeS004G032082P02AtanRatio q11EdgeS004G032082P02AtanIndex q11EdgeS004G032082P02AtanSeries q11EdgeS004G032082P02AtanShifted
    q11EdgeS004G032082P02AtanIndex_exact q11EdgeS004G032082P02AtanRatio_exact q11EdgeS004G032082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082P02AtanSeries.lo = N3.frac (-34989713055901298758202449875227502436702732047995456120809723682187713502284025860897816022693865352896284274813442831863332870082766509460790101541194307) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fd9733a0e35e17c9
  have hBridge9 : q11EdgeS004G032082P02AtanSeries.hi = N3.frac (-34989713053994029288677047716910361181400440742858581330982366589399880171235230749137344349752940413562046436791798176231757153931913007634872462746514877) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db1520b37fcd6e4f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-34989713055901298758202449875227502436702732047995456120809723682187713502284025860897816022693865352896284274813442831863332870082766509460790101541194307 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (125358001069979212318159920392754498418801228522337914139808712137338645354006613926042692000614111103876328612943291987338976502047035720258738555162880304823887883863853 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G032082P02AtanSeries.lo) = N3.frac (125358001069979212318159920392754498418801228522337914139808712137338645354006613926042692000614111103876328612943291987338976502047035720258738555162880304823887883863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-34989713053994029288677047716910361181400440742858581330982366589399880171235230749137344349752940413562046436791798176231757153931913007634872462746514877 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (125358001070161103709115126988877213947566672434129954765448000720442288996220756810661220254958060960269633055346066025164438820607667814233544633313461230594235897542867 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G032082P02AtanSeries.hi) = N3.frac (125358001070161103709115126988877213947566672434129954765448000720442288996220756810661220254958060960269633055346066025164438820607667814233544633313461230594235897542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082P02AtanShifted.lo = N3.frac (125358001069979212318159920392754498418801228522337914139808712137338645354006613926042692000614111103876328612943291987338976502047035720258738555162880304823887883863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_452e07765d2deae5
  have hBridge21 : q11EdgeS004G032082P02AtanShifted.hi = N3.frac (125358001070161103709115126988877213947566672434129954765448000720442288996220756810661220254958060960269633055346066025164438820607667814233544633313461230594235897542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f500307709ce02c
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (125358001069979212318159920392754498418801228522337914139808712137338645354006613926042692000614111103876328612943291987338976502047035720258738555162880304823887883863853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (125358001069979212318159920392754498418801228522337914139808712137338645354006613926042692000614111103876328612943291987338976502047035720258738555162880304823887883863853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G032082P02AtanSeries.lo) = q11EdgeS004G032082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (125358001070161103709115126988877213947566672434129954765448000720442288996220756810661220254958060960269633055346066025164438820607667814233544633313461230594235897542867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (125358001070161103709115126988877213947566672434129954765448000720442288996220756810661220254958060960269633055346066025164438820607667814233544633313461230594235897542867 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G032082P02AtanSeries.hi) = q11EdgeS004G032082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_18b8ce0fe6bbf880 : q11EdgeS004G032082P02AtanPositive.lo = N3.frac (188788225308697632862783861561814496894032622459695003973264324673880317804244489128583109547829039618705475804216828593029859349147813080502563385059679830379680656983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44132f118e66510c : q11EdgeS004G032082P02AtanPositive.hi = N3.frac (188788225308879524254739026653574431054354219596134391629961004214042405005501837170508836877551736798535716697552900379057237430285254143923239358779850379699339539839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G032082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P02AtanPositive_exact : atanP q11EdgeS004G032082P02AtanMagnitude = q11EdgeS004G032082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082P02AtanMagnitude q11EdgeS004G032082P02AtanReduced q11EdgeS004G032082P02AtanShifted q11EdgeS004G032082P02AtanPositive
    q11EdgeS004G032082P02AtanReduced_exact q11EdgeS004G032082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P02AtanMagnitude = N3.frac (535966925489587802069) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (1 : Int) * 388173723612500000000 < (535966925489587802069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147793201877087802068 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082P02AtanShifted.lo = N3.frac (125358001069979212318159920392754498418801228522337914139808712137338645354006613926042692000614111103876328612943291987338976502047035720258738555162880304823887883863853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_452e07765d2deae5
  have hBridge24 : q11EdgeS004G032082P02AtanShifted.hi = N3.frac (125358001070161103709115126988877213947566672434129954765448000720442288996220756810661220254958060960269633055346066025164438820607667814233544633313461230594235897542867) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f500307709ce02c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (125358001070161103709115126988877213947566672434129954765448000720442288996220756810661220254958060960269633055346066025164438820607667814233544633313461230594235897542867 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (188788225308697632862783861561814496894032622459695003973264324673880317804244489128583109547829039618705475804216828593029859349147813080502563385059679830379680656983853 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082P02AtanShifted.hi) = N3.frac (188788225308697632862783861561814496894032622459695003973264324673880317804244489128583109547829039618705475804216828593029859349147813080502563385059679830379680656983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (125358001069979212318159920392754498418801228522337914139808712137338645354006613926042692000614111103876328612943291987338976502047035720258738555162880304823887883863853 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (188788225308879524254739026653574431054354219596134391629961004214042405005501837170508836877551736798535716697552900379057237430285254143923239358779850379699339539839187 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082P02AtanShifted.lo) = N3.frac (188788225308879524254739026653574431054354219596134391629961004214042405005501837170508836877551736798535716697552900379057237430285254143923239358779850379699339539839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082P02AtanPositive.lo = N3.frac (188788225308697632862783861561814496894032622459695003973264324673880317804244489128583109547829039618705475804216828593029859349147813080502563385059679830379680656983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18b8ce0fe6bbf880
  have hBridge46 : q11EdgeS004G032082P02AtanPositive.hi = N3.frac (188788225308879524254739026653574431054354219596134391629961004214042405005501837170508836877551736798535716697552900379057237430285254143923239358779850379699339539839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44132f118e66510c
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (188788225308697632862783861561814496894032622459695003973264324673880317804244489128583109547829039618705475804216828593029859349147813080502563385059679830379680656983853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (188788225308697632862783861561814496894032622459695003973264324673880317804244489128583109547829039618705475804216828593029859349147813080502563385059679830379680656983853 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082P02AtanShifted.hi) = q11EdgeS004G032082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (188788225308879524254739026653574431054354219596134391629961004214042405005501837170508836877551736798535716697552900379057237430285254143923239358779850379699339539839187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (188788225308879524254739026653574431054354219596134391629961004214042405005501837170508836877551736798535716697552900379057237430285254143923239358779850379699339539839187 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082P02AtanShifted.lo) = q11EdgeS004G032082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082P02AtanValue_exact : atanI q11EdgeS004G032082P02AtanArgument = q11EdgeS004G032082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082P02AtanArgument q11EdgeS004G032082P02AtanMagnitude q11EdgeS004G032082P02AtanPositive q11EdgeS004G032082P02AtanValue
    q11EdgeS004G032082P02AtanMagnitude_exact q11EdgeS004G032082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P02AtanArgument = N3.frac (535966925489587802069) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (0 : Int) * 388173723612500000000 ≤ (535966925489587802069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535966925489587802069 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P02AtanPositive.lo = N3.frac (188788225308697632862783861561814496894032622459695003973264324673880317804244489128583109547829039618705475804216828593029859349147813080502563385059679830379680656983853) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18b8ce0fe6bbf880
  have hBridge10 : q11EdgeS004G032082P02AtanPositive.hi = N3.frac (188788225308879524254739026653574431054354219596134391629961004214042405005501837170508836877551736798535716697552900379057237430285254143923239358779850379699339539839187) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44132f118e66510c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1037917322667 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (188788225308697632862783861561814496894032622459695003973264324673880317804244489128583109547829039618705475804216828593029859349147813080502563385059679830379680656983853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127781962899099517575089980208600867026009841487798596348581466775584176854474193571352235151187756621588188860902782673174466932928157973835258077070255275377314578300928 rfl
  have hInt13 : (188788225308697632862783861561814496894032622459695003973264324673880317804244489128583109547829039618705475804216828593029859349147813080502563385059679830379680656983853 : Int) * 1099511627776 < ((1037917322667 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 72209736228344208736140664720868539185468349923890115460059564685855638221275271116035055035471793018794963654459011215999512180989766736026915758193744724622685421699071 rfl
  have hBridge14 : (rdn q11EdgeS004G032082P02AtanPositive.lo) = N3.frac (1037917322667) 1099511627776 := root129_rdn_cert (1037917322667 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1037917322669 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (188788225308879524254739026653574431054354219596134391629961004214042405005501837170508836877551736798535716697552900379057237430285254143923239358779850379699339539839187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 127781964218721792515636948512918479949103137251358272837792100850267221237447478880097587852800966963349716818091035276811713039942123783291603248600482920703299642458111 rfl
  have hInt17 : (188788225308879524254739026653574431054354219596134391629961004214042405005501837170508836877551736798535716697552900379057237430285254143923239358779850379699339539839187 : Int) * 1099511627776 ≤ (1037917322669 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 72209734908721933795593696416550926262375054160330438970848930611172593838301985807289702333858582677033435697270758612362266073975800926570570586663517079296700357541888 rfl
  have hBridge18 : (rup q11EdgeS004G032082P02AtanPositive.hi) = N3.frac (1037917322669) 1099511627776 := root129_rup_cert (1037917322669 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082P02AtanValue.lo = N3.frac (1037917322667) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G032082P02AtanValue.hi = N3.frac (1037917322669) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1037917322667 : Int) * 1099511627776 = (1037917322667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082P02AtanPositive.lo) = q11EdgeS004G032082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1037917322669 : Int) * 1099511627776 = (1037917322669 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082P02AtanPositive.hi) = q11EdgeS004G032082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082P02 : EV := ⟨⟨((256555813383 : Rat) / 1099511627776), ((128277907791 : Rat) / 549755813888)⟩, ⟨((541400054229 : Rat) / 1099511627776), ((270700027943 : Rat) / 549755813888)⟩, ⟨((1037917322667 : Rat) / 1099511627776), ((1037917322669 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G032082P02AtU_exact : edge q11EdgeS004G032082P02U q11EdgeS004G032082Y = q11EdgeS004G032082P02 := by
  refine q11Edge082_exact q11EdgeS004G032082P02U q11EdgeS004G032082Y q11EdgeS004G032082P02LogArgument q11EdgeS004G032082P02AtanArgument q11EdgeS004G032082P02LogValue q11EdgeS004G032082P02AtanValue q11EdgeS004G032082P02
    q11EdgeS004G032082P02LogArgument_exact q11EdgeS004G032082P02AtanArgument_exact q11EdgeS004G032082P02LogValue_exact q11EdgeS004G032082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P02U = N3.frac (535966925489587802069) (404445669809923405000) := rfl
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
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (535966925489587802069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535966925489587802069 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082P02LogValue.lo = N3.frac (541400054229) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G032082P02LogValue.hi = N3.frac (270700027943) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (541400054229 : Int) * (1099511627776 : Int) = (541400054229 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.lo) = N3.frac (541400054229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (270700027943 : Int) * (549755813888 : Int) = (270700027943 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.hi) = N3.frac (270700027943) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082P02AtanValue.lo = N3.frac (1037917322667) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G032082P02AtanValue.hi = N3.frac (1037917322669) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((541400054229 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-558111573547 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.lo) - (1 : Rat)) = N3.frac (-558111573547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (535966925489587802069 : Int) * (-558111573547 : Int) * (444692716759663503549430497280000 : Int) = (-299129344154141551577146772268743 : Int) * 404445669809923405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.lo) - (1 : Rat))) = N3.frac (-299129344154141551577146772268743) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (1037917322667 : Int) * (2779329479747896897183940608 : Int) = (2518076449634787746090859375 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082P02AtanValue.lo) = N3.frac (2518076449634787746090859375) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (444692716759663503549430497280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-299129344154141551577146772268743 : Int) * 2779329479747896897183940608 + (2518076449634787746090859375 : Int) * 444692716759663503549430497280000) * (444692716759663503549430497280000 : Int) = (103762887787424487797390727731257 : Int) * 444692716759663503549430497280000 * 2779329479747896897183940608 := rfl
  have hBridge57 : ((q11EdgeS004G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P02AtanValue.lo)) = N3.frac (103762887787424487797390727731257) (444692716759663503549430497280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((270700027943 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-279055785945 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.hi) - (1 : Rat)) = N3.frac (-279055785945) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44469271675966350354943049728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (535966925489587802069 : Int) * (-279055785945 : Int) * (44469271675966350354943049728000 : Int) = (-29912934326604435604089978424041 : Int) * 404445669809923405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.hi) - (1 : Rat))) = N3.frac (-29912934326604435604089978424041) (44469271675966350354943049728000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (1037917322669 : Int) * (2779329479747896897183940608 : Int) = (2518076449639639917636015625 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082P02AtanValue.hi) = N3.frac (2518076449639639917636015625) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44469271675966350354943049728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44469271675966350354943049728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-29912934326604435604089978424041 : Int) * 2779329479747896897183940608 + (2518076449639639917636015625 : Int) * 44469271675966350354943049728000) * (44469271675966350354943049728000 : Int) = (10376288867629803078086271575959 : Int) * 44469271675966350354943049728000 * 2779329479747896897183940608 := rfl
  have hBridge77 : ((q11EdgeS004G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P02AtanValue.hi)) = N3.frac (10376288867629803078086271575959) (44469271675966350354943049728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (444692716759663503549430497280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (256555813383 : Int) * 444692716759663503549430497280000 ≤ (103762887787424487797390727731257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118023362288479157187038446354432 rfl
  have hInt80 : (103762887787424487797390727731257 : Int) * 1099511627776 < ((256555813383 : Int)+1) * 444692716759663503549430497280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326669354471184346362392050925567 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P02AtanValue.lo))) = N3.frac (256555813383) 1099511627776 := root129_rdn_cert (256555813383 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44469271675966350354943049728000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((256555815582 : Int)-1) * 44469271675966350354943049728000 < (10376288867629803078086271575959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022805732568737667000706269183 rfl
  have hInt84 : (10376288867629803078086271575959 : Int) * 1099511627776 ≤ (256555815582 : Int) * 44469271675966350354943049728000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43446465943397612687942343458816 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P02AtanValue.hi))) = N3.frac (256555815582) 1099511627776 := root129_rup_cert (256555815582 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082P02.g.lo = N3.frac (256555813383) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (256555813383 : Int) * 1099511627776 = (256555813383 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P02AtanValue.lo))) = q11EdgeS004G032082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082P02.g.hi = N3.frac (128277907791) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (256555815582 : Int) * 549755813888 = (128277907791 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P02AtanValue.hi))) = q11EdgeS004G032082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082P02.l.lo = N3.frac (541400054229) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (541400054229 : Int) * 1099511627776 = (541400054229 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.lo) = q11EdgeS004G032082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082P02.l.hi = N3.frac (270700027943) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (270700027943 : Int) * 549755813888 = (270700027943 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P02LogValue.hi) = q11EdgeS004G032082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082P02.a.lo = N3.frac (1037917322667) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1037917322667 : Int) * 1099511627776 = (1037917322667 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G032082P02AtanValue.lo = q11EdgeS004G032082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082P02.a.hi = N3.frac (1037917322669) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1037917322669 : Int) * 1099511627776 = (1037917322669 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G032082P02AtanValue.hi = q11EdgeS004G032082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082P02_exact : edge (q11EdgeS004G032082X - pinnedEdge 2) q11EdgeS004G032082Y = q11EdgeS004G032082P02 := by
  rw [q11EdgeS004G032082P02U_exact]
  exact q11EdgeS004G032082P02AtU_exact

end Li2Lean.P0.Q11Data
end
