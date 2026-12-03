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
def q11EdgeS004G032082P00U : Rat := ((637078342942068653319 : Rat) / 404445669809923405000)
def q11EdgeS004G032082P00LogArgument : Rat := ((556547654749005576350932231762274209715761 : Rat) / 163576299827997588403941811966794025000000)
def q11EdgeS004G032082P00AtanArgument : Rat := ((637078342942068653319 : Rat) / 388173723612500000000)
theorem q11EdgeS004G032082P00U_exact : q11EdgeS004G032082X - pinnedEdge 0 = q11EdgeS004G032082P00U := by
  have hBridge1 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738189760394549504569 : Int) * 32 - (8 : Int) * 404445669809923405000) * (404445669809923405000 : Int) = (637078342942068653319 : Int) * 404445669809923405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G032082X - pinnedEdge 0) = N3.frac (637078342942068653319) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082P00U = N3.frac (637078342942068653319) (404445669809923405000) := rfl
  have hInt9 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637078342942068653319 : Int) * 404445669809923405000 = (637078342942068653319 : Int) * 404445669809923405000 := rfl
  have hBridge12 : (q11EdgeS004G032082X - pinnedEdge 0) = q11EdgeS004G032082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G032082P00LogArgument_exact : q11EdgeS004G032082P00U ^ 2 + q11EdgeS004G032082Y ^ 2 = q11EdgeS004G032082P00LogArgument := by
  have hBridge1 : q11EdgeS004G032082P00U = N3.frac (637078342942068653319) (404445669809923405000) := rfl
  have hInt2 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637078342942068653319 : Int) * (637078342942068653319 : Int) * (163576299827997588403941811966794025000000 : Int) = (405868815045812036300775981762274209715761 : Int) * 404445669809923405000 * 404445669809923405000 := rfl
  have hBridge6 : (q11EdgeS004G032082P00U * q11EdgeS004G032082P00U) = N3.frac (405868815045812036300775981762274209715761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00U ^ 2) = (q11EdgeS004G032082P00U * q11EdgeS004G032082P00U) := pow_two q11EdgeS004G032082P00U
  have hBridge8 : (q11EdgeS004G032082P00U ^ 2) = N3.frac (405868815045812036300775981762274209715761) (163576299827997588403941811966794025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((405868815045812036300775981762274209715761 : Int) * 6543051993119903536157672478671761 + (6027153588127741602006250000000000 : Int) * 163576299827997588403941811966794025000000) * (163576299827997588403941811966794025000000 : Int) = (556547654749005576350932231762274209715761 : Int) * 163576299827997588403941811966794025000000 * 6543051993119903536157672478671761 := rfl
  have hBridge21 : ((q11EdgeS004G032082P00U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = N3.frac (556547654749005576350932231762274209715761) (163576299827997588403941811966794025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G032082P00LogArgument = N3.frac (556547654749005576350932231762274209715761) (163576299827997588403941811966794025000000) := rfl
  have hInt23 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (556547654749005576350932231762274209715761 : Int) * 163576299827997588403941811966794025000000 = (556547654749005576350932231762274209715761 : Int) * 163576299827997588403941811966794025000000 := rfl
  have hBridge26 : ((q11EdgeS004G032082P00U ^ 2) + (q11EdgeS004G032082Y ^ 2)) = q11EdgeS004G032082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G032082P00AtanArgument_exact : q11EdgeS004G032082P00U / q11EdgeS004G032082Y = q11EdgeS004G032082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G032082P00U = N3.frac (637078342942068653319) (404445669809923405000) := rfl
  have hBridge2 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := rfl
  have hInt3 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77634744722500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (637078342942068653319 : Int) * 80889133961984681 * (388173723612500000000 : Int) = (637078342942068653319 : Int) * 404445669809923405000 * (77634744722500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G032082P00U / q11EdgeS004G032082Y) = N3.frac (637078342942068653319) (388173723612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G032082P00AtanArgument = N3.frac (637078342942068653319) (388173723612500000000) := rfl
  have hInt10 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (637078342942068653319 : Int) * 388173723612500000000 = (637078342942068653319 : Int) * 388173723612500000000 := rfl
  have hBridge13 : (q11EdgeS004G032082P00U / q11EdgeS004G032082Y) = q11EdgeS004G032082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G032082P00LogK : Int := 2
def q11EdgeS004G032082P00LogDown : Rat := ((233809321113 : Rat) / 274877906944)
def q11EdgeS004G032082P00LogUp : Rat := ((935237284453 : Rat) / 1099511627776)
def q11EdgeS004G032082P00LogY : Rat := ((-41068585831 : Rat) / 508687228057)
theorem q11EdgeS004G032082P00LogK_exact : logRed q11EdgeS004G032082P00LogArgument = q11EdgeS004G032082P00LogK := by
  have hBridge1 : q11EdgeS004G032082P00LogArgument = N3.frac (556547654749005576350932231762274209715761) (163576299827997588403941811966794025000000) := rfl
  have hInt2 : (163576299827997588403941811966794025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12791618302751377443388154225453848154159 : Int) * 556547654749005576350932231762274209715761 + (43521862117718762082883518108004607102796 : Int) * 163576299827997588403941811966794025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G032082P00LogArgument.num = (556547654749005576350932231762274209715761 : Int) ∧ q11EdgeS004G032082P00LogArgument.den = (163576299827997588403941811966794025000000 : Nat) := N3.canonical hInt2 (-12791618302751377443388154225453848154159) (43521862117718762082883518108004607102796) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 556547654749005576350932231762274209715761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (556547654749005576350932231762274209715761 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 556547654749005576350932231762274209715761 = 138 := N3.log2 hInt5 hInt6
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
  have hInt21 : (556547654749005576350932231762274209715761 : Int) * 1 * (654305199311990353615767247867176100000000 : Int) = (556547654749005576350932231762274209715761 : Int) * 163576299827997588403941811966794025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G032082P00LogArgument / pow2z (2 : Int)) = N3.frac (556547654749005576350932231762274209715761) (654305199311990353615767247867176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (556547654749005576350932231762274209715761 : Int) * 3 ≤ (4 : Int) * 654305199311990353615767247867176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 947577833000944685410272296181881770852717 rfl
  have hBridge42 : (q11EdgeS004G032082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (654305199311990353615767247867176100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654305199311990353615767247867176099999999 rfl
  have hInt45 : (2 : Int) * 654305199311990353615767247867176100000000 ≤ (556547654749005576350932231762274209715761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361032565623036021821262199552470429147283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G032082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G032082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G032082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 556547654749005576350932231762274209715761 : Int) - (Nat.log2 163576299827997588403941811966794025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G032082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G032082P00LogDown_exact : rdn (q11EdgeS004G032082P00LogArgument / pow2z q11EdgeS004G032082P00LogK) = q11EdgeS004G032082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G032082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P00LogArgument = N3.frac (556547654749005576350932231762274209715761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (654305199311990353615767247867176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556547654749005576350932231762274209715761 : Int) * 1 * (654305199311990353615767247867176100000000 : Int) = (556547654749005576350932231762274209715761 : Int) * 163576299827997588403941811966794025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P00LogArgument / pow2z q11EdgeS004G032082P00LogK) = N3.frac (556547654749005576350932231762274209715761) (654305199311990353615767247867176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (654305199311990353615767247867176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (935237284452 : Int) * 654305199311990353615767247867176100000000 ≤ (556547654749005576350932231762274209715761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623900932085168054223240842564374192577536 rfl
  have hInt18 : (556547654749005576350932231762274209715761 : Int) * 1099511627776 < ((935237284452 : Int)+1) * 654305199311990353615767247867176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30404267226822299392526405302801907422463 rfl
  have hBridge19 : (rdn (q11EdgeS004G032082P00LogArgument / pow2z q11EdgeS004G032082P00LogK)) = N3.frac (935237284452) 1099511627776 := root129_rdn_cert (935237284452 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P00LogDown = N3.frac (233809321113) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (935237284452 : Int) * 274877906944 = (233809321113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G032082P00LogArgument / pow2z q11EdgeS004G032082P00LogK)) = q11EdgeS004G032082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P00LogUp_exact : rup (q11EdgeS004G032082P00LogArgument / pow2z q11EdgeS004G032082P00LogK) = q11EdgeS004G032082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G032082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G032082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G032082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P00LogArgument = N3.frac (556547654749005576350932231762274209715761) (163576299827997588403941811966794025000000) := rfl
  have hInt10 : (163576299827997588403941811966794025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (654305199311990353615767247867176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556547654749005576350932231762274209715761 : Int) * 1 * (654305199311990353615767247867176100000000 : Int) = (556547654749005576350932231762274209715761 : Int) * 163576299827997588403941811966794025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P00LogArgument / pow2z q11EdgeS004G032082P00LogK) = N3.frac (556547654749005576350932231762274209715761) (654305199311990353615767247867176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (654305199311990353615767247867176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((935237284453 : Int)-1) * 654305199311990353615767247867176100000000 < (556547654749005576350932231762274209715761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623900932085168054223240842564374192577535 rfl
  have hInt18 : (556547654749005576350932231762274209715761 : Int) * 1099511627776 ≤ (935237284453 : Int) * 654305199311990353615767247867176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30404267226822299392526405302801907422464 rfl
  have hBridge19 : (rup (q11EdgeS004G032082P00LogArgument / pow2z q11EdgeS004G032082P00LogK)) = N3.frac (935237284453) 1099511627776 := root129_rup_cert (935237284453 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G032082P00LogUp = N3.frac (935237284453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (935237284453 : Int) * 1099511627776 = (935237284453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G032082P00LogArgument / pow2z q11EdgeS004G032082P00LogK)) = q11EdgeS004G032082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G032082P00LogY_exact : logCoordinate q11EdgeS004G032082P00LogDown = q11EdgeS004G032082P00LogY := by
  have hBridge1 : q11EdgeS004G032082P00LogDown = N3.frac (233809321113) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((233809321113 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-41068585831 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G032082P00LogDown - (1 : Rat)) = N3.frac (-41068585831) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((233809321113 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (508687228057 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G032082P00LogDown + (1 : Rat)) = N3.frac (508687228057) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-41068585831 : Int) * 274877906944 * (508687228057 : Int) = (-41068585831 : Int) * 274877906944 * (508687228057 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G032082P00LogDown - (1 : Rat)) / (q11EdgeS004G032082P00LogDown + (1 : Rat))) = N3.frac (-41068585831) (508687228057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G032082P00LogDown = ((q11EdgeS004G032082P00LogDown - (1 : Rat)) / (q11EdgeS004G032082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G032082P00LogDown = N3.frac (-41068585831) (508687228057) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt23 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-41068585831 : Int) * 508687228057 = (-41068585831 : Int) * 508687228057 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G032082P00LogDown = q11EdgeS004G032082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G032082P00LogH0 : Rat := ((575519172447262399584710072151558910278402679668036350918198786155640283335841809209052942258722398404288402384680611316 : Rat) / 574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255)
def q11EdgeS004G032082P00LogH1 : Rat := ((742666219300770571419189860807803863097737825723457204282114083402628631833182222635286339082501 : Rat) / 2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495)
def q11EdgeS004G032082P00LogH2 : Rat := ((1723327144462228004390278534987152439449339099934870203591336669373007776 : Rat) / 8576502150528527506304072370082326758384129727784560769952603453489508255)
def q11EdgeS004G032082P00LogH3 : Rat := ((6662639986054134088309029301661925804182152866575 : Rat) / 46401986054752563322460396880417760529969034396693)
def q11EdgeS004G032082P00LogH4 : Rat := ((2861569314550881533592788 : Rat) / 25617506902843118471529651)
def q11EdgeS004G032082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P00LogP1 : Rat := ((1686628742158213960561 : Rat) / 258762695988314327995249)
def q11EdgeS004G032082P00LogP2 : Rat := ((2844716513874198990560705745840397663434721 : Rat) / 66958132835140784015094367792810621255366572001)
def q11EdgeS004G032082P00LogP3 : Rat := ((4797980635592339656040390935146999154007361645074199500092038481 : Rat) / 17326266970764702032937519939560256077543696419766789434247683744423249)
def q11EdgeS004G032082P00LogP4 : Rat := ((8092412044308575777956165403349677485034869863060168679914697227050828594103028347841 : Rat) / 4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001)
def q11EdgeS004G032082P00LogP5 : Rat := ((13648894747318153984207476978043225769002444914176261139136295449665658741654495178239191850217980963498801 : Rat) / 1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249)
def q11EdgeS004G032082P00LogP6 : Rat := ((23020618179519071623399579237447734279840022645291577007328994970479661105915070493906843113448105823060830908550390081984787361 : Rat) / 300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001)
theorem q11EdgeS004G032082P00LogH6_exact : hsum (q11EdgeS004G032082P00LogY ^ 2) 6 0 = q11EdgeS004G032082P00LogH6 := by
  have hBridge1 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt2 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge6 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge8 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G032082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G032082P00LogH5_exact : hsum (q11EdgeS004G032082P00LogY ^ 2) 5 1 = q11EdgeS004G032082P00LogH5 := by
  have hBridge1 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt2 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge6 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge8 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1686628742158213960561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 258762695988314327995249 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH6)) = q11EdgeS004G032082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 5 0 q11EdgeS004G032082P00LogH6 q11EdgeS004G032082P00LogH5 q11EdgeS004G032082P00LogH6_exact hBridge32
theorem q11EdgeS004G032082P00LogH4_exact : hsum (q11EdgeS004G032082P00LogY ^ 2) 4 2 = q11EdgeS004G032082P00LogH4 := by
  have hBridge1 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt2 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge6 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge8 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P00LogH4 = N3.frac (2861569314550881533592788) (25617506902843118471529651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2846389655871457607947739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1686628742158213960561 : Int) * (1 : Int) * (2846389655871457607947739 : Int) = (1686628742158213960561 : Int) * 258762695988314327995249 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH5) = N3.frac (1686628742158213960561) (2846389655871457607947739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2846389655871457607947739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25617506902843118471529651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2846389655871457607947739 + (1686628742158213960561 : Int) * 9) * (25617506902843118471529651 : Int) = (2861569314550881533592788 : Int) * 9 * 2846389655871457607947739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH5)) = N3.frac (2861569314550881533592788) (25617506902843118471529651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25617506902843118471529651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25617506902843118471529651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2861569314550881533592788 : Int) * 25617506902843118471529651 = (2861569314550881533592788 : Int) * 25617506902843118471529651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH5)) = q11EdgeS004G032082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 4 1 q11EdgeS004G032082P00LogH5 q11EdgeS004G032082P00LogH4 q11EdgeS004G032082P00LogH5_exact hBridge32
theorem q11EdgeS004G032082P00LogH3_exact : hsum (q11EdgeS004G032082P00LogY ^ 2) 3 3 = q11EdgeS004G032082P00LogH3 := by
  have hBridge1 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt2 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge6 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge8 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P00LogH3 = N3.frac (6662639986054134088309029301661925804182152866575) (46401986054752563322460396880417760529969034396693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P00LogH4 = N3.frac (2861569314550881533592788) (25617506902843118471529651) := rfl
  have hInt19 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25617506902843118471529651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6628855150678937617494342411488251504281290628099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1686628742158213960561 : Int) * (2861569314550881533592788 : Int) * (6628855150678937617494342411488251504281290628099 : Int) = (4826405053599495830669555739096328557266034068 : Int) * 258762695988314327995249 * 25617506902843118471529651 := rfl
  have hBridge23 : ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH4) = N3.frac (4826405053599495830669555739096328557266034068) (6628855150678937617494342411488251504281290628099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6628855150678937617494342411488251504281290628099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46401986054752563322460396880417760529969034396693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6628855150678937617494342411488251504281290628099 + (4826405053599495830669555739096328557266034068 : Int) * 7) * (46401986054752563322460396880417760529969034396693 : Int) = (6662639986054134088309029301661925804182152866575 : Int) * 7 * 6628855150678937617494342411488251504281290628099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH4)) = N3.frac (6662639986054134088309029301661925804182152866575) (46401986054752563322460396880417760529969034396693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46401986054752563322460396880417760529969034396693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46401986054752563322460396880417760529969034396693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6662639986054134088309029301661925804182152866575 : Int) * 46401986054752563322460396880417760529969034396693 = (6662639986054134088309029301661925804182152866575 : Int) * 46401986054752563322460396880417760529969034396693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH4)) = q11EdgeS004G032082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 3 2 q11EdgeS004G032082P00LogH4 q11EdgeS004G032082P00LogH3 q11EdgeS004G032082P00LogH4_exact hBridge32
theorem q11EdgeS004G032082P00LogH2_exact : hsum (q11EdgeS004G032082P00LogY ^ 2) 2 4 = q11EdgeS004G032082P00LogH2 := by
  have hBridge1 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt2 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge6 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge8 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P00LogH2 = N3.frac (1723327144462228004390278534987152439449339099934870203591336669373007776) (8576502150528527506304072370082326758384129727784560769952603453489508255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P00LogH3 = N3.frac (6662639986054134088309029301661925804182152866575) (46401986054752563322460396880417760529969034396693) := rfl
  have hInt19 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46401986054752563322460396880417760529969034396693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1715300430105705501260814474016465351676825945556912153990520690697901651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1686628742158213960561 : Int) * (6662639986054134088309029301661925804182152866575 : Int) * (1715300430105705501260814474016465351676825945556912153990520690697901651 : Int) = (1605342871304500625892812194137417554502630875591609920163195735021225 : Int) * 258762695988314327995249 * 46401986054752563322460396880417760529969034396693 := rfl
  have hBridge23 : ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH3) = N3.frac (1605342871304500625892812194137417554502630875591609920163195735021225) (1715300430105705501260814474016465351676825945556912153990520690697901651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1715300430105705501260814474016465351676825945556912153990520690697901651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8576502150528527506304072370082326758384129727784560769952603453489508255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1715300430105705501260814474016465351676825945556912153990520690697901651 + (1605342871304500625892812194137417554502630875591609920163195735021225 : Int) * 5) * (8576502150528527506304072370082326758384129727784560769952603453489508255 : Int) = (1723327144462228004390278534987152439449339099934870203591336669373007776 : Int) * 5 * 1715300430105705501260814474016465351676825945556912153990520690697901651 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH3)) = N3.frac (1723327144462228004390278534987152439449339099934870203591336669373007776) (8576502150528527506304072370082326758384129727784560769952603453489508255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8576502150528527506304072370082326758384129727784560769952603453489508255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8576502150528527506304072370082326758384129727784560769952603453489508255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1723327144462228004390278534987152439449339099934870203591336669373007776 : Int) * 8576502150528527506304072370082326758384129727784560769952603453489508255 = (1723327144462228004390278534987152439449339099934870203591336669373007776 : Int) * 8576502150528527506304072370082326758384129727784560769952603453489508255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH3)) = q11EdgeS004G032082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 2 3 q11EdgeS004G032082P00LogH3 q11EdgeS004G032082P00LogH2 q11EdgeS004G032082P00LogH3_exact hBridge32
theorem q11EdgeS004G032082P00LogH1_exact : hsum (q11EdgeS004G032082P00LogY ^ 2) 1 5 = q11EdgeS004G032082P00LogH1 := by
  have hBridge1 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt2 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge6 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge8 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P00LogH1 = N3.frac (742666219300770571419189860807803863097737825723457204282114083402628631833182222635286339082501) (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P00LogH2 = N3.frac (1723327144462228004390278534987152439449339099934870203591336669373007776) (8576502150528527506304072370082326758384129727784560769952603453489508255) := rfl
  have hInt19 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8576502150528527506304072370082326758384129727784560769952603453489508255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1686628742158213960561 : Int) * (1723327144462228004390278534987152439449339099934870203591336669373007776 : Int) * (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 : Int) = (2906613093991434298429593653535777168096932173551295090331150840822719814360551940870010322336 : Int) * 258762695988314327995249 * 8576502150528527506304072370082326758384129727784560769952603453489508255 := rfl
  have hBridge23 : ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH2) = N3.frac (2906613093991434298429593653535777168096932173551295090331150840822719814360551940870010322336) (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 + (2906613093991434298429593653535777168096932173551295090331150840822719814360551940870010322336 : Int) * 3) * (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 : Int) = (742666219300770571419189860807803863097737825723457204282114083402628631833182222635286339082501 : Int) * 3 * 2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH2)) = N3.frac (742666219300770571419189860807803863097737825723457204282114083402628631833182222635286339082501) (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (742666219300770571419189860807803863097737825723457204282114083402628631833182222635286339082501 : Int) * 2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 = (742666219300770571419189860807803863097737825723457204282114083402628631833182222635286339082501 : Int) * 2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH2)) = q11EdgeS004G032082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 1 4 q11EdgeS004G032082P00LogH2 q11EdgeS004G032082P00LogH1 q11EdgeS004G032082P00LogH2_exact hBridge32
theorem q11EdgeS004G032082P00LogH0_exact : hsum (q11EdgeS004G032082P00LogY ^ 2) 0 6 = q11EdgeS004G032082P00LogH0 := by
  have hBridge1 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt2 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge6 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge8 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G032082P00LogH0 = N3.frac (575519172447262399584710072151558910278402679668036350918198786155640283335841809209052942258722398404288402384680611316) (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G032082P00LogH1 = N3.frac (742666219300770571419189860807803863097737825723457204282114083402628631833182222635286339082501) (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495) := rfl
  have hInt19 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1686628742158213960561 : Int) * (742666219300770571419189860807803863097737825723457204282114083402628631833182222635286339082501 : Int) * (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 : Int) = (1252602191302654952433808441776846471835694732042938799996508039000720326711147437060701404199649610182282886139243061 : Int) * 258762695988314327995249 * 2219278818620337411362280801462804257788922680649717727575348797685417736056465012083248986280495 := rfl
  have hBridge23 : ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH1) = N3.frac (1252602191302654952433808441776846471835694732042938799996508039000720326711147437060701404199649610182282886139243061) (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 + (1252602191302654952433808441776846471835694732042938799996508039000720326711147437060701404199649610182282886139243061 : Int) * 1) * (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 : Int) = (575519172447262399584710072151558910278402679668036350918198786155640283335841809209052942258722398404288402384680611316 : Int) * 1 * 574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH1)) = N3.frac (575519172447262399584710072151558910278402679668036350918198786155640283335841809209052942258722398404288402384680611316) (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (575519172447262399584710072151558910278402679668036350918198786155640283335841809209052942258722398404288402384680611316 : Int) * 574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 = (575519172447262399584710072151558910278402679668036350918198786155640283335841809209052942258722398404288402384680611316 : Int) * 574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G032082P00LogY ^ 2) * q11EdgeS004G032082P00LogH1)) = q11EdgeS004G032082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 0 5 q11EdgeS004G032082P00LogH1 q11EdgeS004G032082P00LogH0 q11EdgeS004G032082P00LogH1_exact hBridge32
theorem q11EdgeS004G032082P00LogP0_exact : (q11EdgeS004G032082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P00LogP0 := by
  have hBridge1 : q11EdgeS004G032082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G032082P00LogP1_exact : (q11EdgeS004G032082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P00LogP1 := by
  have hBridge1 : q11EdgeS004G032082P00LogP1 = N3.frac (1686628742158213960561) (258762695988314327995249) := rfl
  have hBridge2 : q11EdgeS004G032082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt4 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge8 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge10 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1686628742158213960561 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 1 * 258762695988314327995249 := rfl
  have hBridge15 : (q11EdgeS004G032082P00LogP0 * (q11EdgeS004G032082P00LogY ^ 2)) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1686628742158213960561 : Int) * 258762695988314327995249 = (1686628742158213960561 : Int) * 258762695988314327995249 := rfl
  have hBridge19 : (q11EdgeS004G032082P00LogP0 * (q11EdgeS004G032082P00LogY ^ 2)) = q11EdgeS004G032082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 0 q11EdgeS004G032082P00LogP0 q11EdgeS004G032082P00LogP1 q11EdgeS004G032082P00LogP0_exact hBridge19
theorem q11EdgeS004G032082P00LogP2_exact : (q11EdgeS004G032082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P00LogP2 := by
  have hBridge1 : q11EdgeS004G032082P00LogP2 = N3.frac (2844716513874198990560705745840397663434721) (66958132835140784015094367792810621255366572001) := rfl
  have hBridge2 : q11EdgeS004G032082P00LogP1 = N3.frac (1686628742158213960561) (258762695988314327995249) := rfl
  have hBridge3 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt4 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge8 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge10 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge9.trans hBridge8
  have hInt11 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66958132835140784015094367792810621255366572001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1686628742158213960561 : Int) * (1686628742158213960561 : Int) * (66958132835140784015094367792810621255366572001 : Int) = (2844716513874198990560705745840397663434721 : Int) * 258762695988314327995249 * 258762695988314327995249 := rfl
  have hBridge15 : (q11EdgeS004G032082P00LogP1 * (q11EdgeS004G032082P00LogY ^ 2)) = N3.frac (2844716513874198990560705745840397663434721) (66958132835140784015094367792810621255366572001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66958132835140784015094367792810621255366572001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (66958132835140784015094367792810621255366572001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2844716513874198990560705745840397663434721 : Int) * 66958132835140784015094367792810621255366572001 = (2844716513874198990560705745840397663434721 : Int) * 66958132835140784015094367792810621255366572001 := rfl
  have hBridge19 : (q11EdgeS004G032082P00LogP1 * (q11EdgeS004G032082P00LogY ^ 2)) = q11EdgeS004G032082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 1 q11EdgeS004G032082P00LogP1 q11EdgeS004G032082P00LogP2 q11EdgeS004G032082P00LogP1_exact hBridge19
theorem q11EdgeS004G032082P00LogP3_exact : (q11EdgeS004G032082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P00LogP3 := by
  have hBridge1 : q11EdgeS004G032082P00LogP3 = N3.frac (4797980635592339656040390935146999154007361645074199500092038481) (17326266970764702032937519939560256077543696419766789434247683744423249) := rfl
  have hBridge2 : q11EdgeS004G032082P00LogP2 = N3.frac (2844716513874198990560705745840397663434721) (66958132835140784015094367792810621255366572001) := rfl
  have hBridge3 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt4 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge8 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge10 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge9.trans hBridge8
  have hInt11 : (66958132835140784015094367792810621255366572001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17326266970764702032937519939560256077543696419766789434247683744423249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2844716513874198990560705745840397663434721 : Int) * (1686628742158213960561 : Int) * (17326266970764702032937519939560256077543696419766789434247683744423249 : Int) = (4797980635592339656040390935146999154007361645074199500092038481 : Int) * 66958132835140784015094367792810621255366572001 * 258762695988314327995249 := rfl
  have hBridge15 : (q11EdgeS004G032082P00LogP2 * (q11EdgeS004G032082P00LogY ^ 2)) = N3.frac (4797980635592339656040390935146999154007361645074199500092038481) (17326266970764702032937519939560256077543696419766789434247683744423249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17326266970764702032937519939560256077543696419766789434247683744423249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17326266970764702032937519939560256077543696419766789434247683744423249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4797980635592339656040390935146999154007361645074199500092038481 : Int) * 17326266970764702032937519939560256077543696419766789434247683744423249 = (4797980635592339656040390935146999154007361645074199500092038481 : Int) * 17326266970764702032937519939560256077543696419766789434247683744423249 := rfl
  have hBridge19 : (q11EdgeS004G032082P00LogP2 * (q11EdgeS004G032082P00LogY ^ 2)) = q11EdgeS004G032082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 2 q11EdgeS004G032082P00LogP2 q11EdgeS004G032082P00LogP3 q11EdgeS004G032082P00LogP2_exact hBridge19
theorem q11EdgeS004G032082P00LogP4_exact : (q11EdgeS004G032082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P00LogP4 := by
  have hBridge1 : q11EdgeS004G032082P00LogP4 = N3.frac (8092412044308575777956165403349677485034869863060168679914697227050828594103028347841) (4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001) := rfl
  have hBridge2 : q11EdgeS004G032082P00LogP3 = N3.frac (4797980635592339656040390935146999154007361645074199500092038481) (17326266970764702032937519939560256077543696419766789434247683744423249) := rfl
  have hBridge3 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt4 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge8 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge10 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge9.trans hBridge8
  have hInt11 : (17326266970764702032937519939560256077543696419766789434247683744423249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4797980635592339656040390935146999154007361645074199500092038481 : Int) * (1686628742158213960561 : Int) * (4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001 : Int) = (8092412044308575777956165403349677485034869863060168679914697227050828594103028347841 : Int) * 17326266970764702032937519939560256077543696419766789434247683744423249 * 258762695988314327995249 := rfl
  have hBridge15 : (q11EdgeS004G032082P00LogP3 * (q11EdgeS004G032082P00LogY ^ 2)) = N3.frac (8092412044308575777956165403349677485034869863060168679914697227050828594103028347841) (4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8092412044308575777956165403349677485034869863060168679914697227050828594103028347841 : Int) * 4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001 = (8092412044308575777956165403349677485034869863060168679914697227050828594103028347841 : Int) * 4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001 := rfl
  have hBridge19 : (q11EdgeS004G032082P00LogP3 * (q11EdgeS004G032082P00LogY ^ 2)) = q11EdgeS004G032082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 3 q11EdgeS004G032082P00LogP3 q11EdgeS004G032082P00LogP4 q11EdgeS004G032082P00LogP3_exact hBridge19
theorem q11EdgeS004G032082P00LogP5_exact : (q11EdgeS004G032082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P00LogP5 := by
  have hBridge1 : q11EdgeS004G032082P00LogP5 = N3.frac (13648894747318153984207476978043225769002444914176261139136295449665658741654495178239191850217980963498801) (1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249) := rfl
  have hBridge2 : q11EdgeS004G032082P00LogP4 = N3.frac (8092412044308575777956165403349677485034869863060168679914697227050828594103028347841) (4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001) := rfl
  have hBridge3 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt4 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge8 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge10 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge9.trans hBridge8
  have hInt11 : (4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8092412044308575777956165403349677485034869863060168679914697227050828594103028347841 : Int) * (1686628742158213960561 : Int) * (1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249 : Int) = (13648894747318153984207476978043225769002444914176261139136295449665658741654495178239191850217980963498801 : Int) * 4483391552768358406792486467601624763209944809393369146616866257950338860720131337541917144001 * 258762695988314327995249 := rfl
  have hBridge15 : (q11EdgeS004G032082P00LogP4 * (q11EdgeS004G032082P00LogY ^ 2)) = N3.frac (13648894747318153984207476978043225769002444914176261139136295449665658741654495178239191850217980963498801) (1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13648894747318153984207476978043225769002444914176261139136295449665658741654495178239191850217980963498801 : Int) * 1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249 = (13648894747318153984207476978043225769002444914176261139136295449665658741654495178239191850217980963498801 : Int) * 1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249 := rfl
  have hBridge19 : (q11EdgeS004G032082P00LogP4 * (q11EdgeS004G032082P00LogY ^ 2)) = q11EdgeS004G032082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 4 q11EdgeS004G032082P00LogP4 q11EdgeS004G032082P00LogP5 q11EdgeS004G032082P00LogP4_exact hBridge19
theorem q11EdgeS004G032082P00LogP6_exact : (q11EdgeS004G032082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P00LogP6 := by
  have hBridge1 : q11EdgeS004G032082P00LogP6 = N3.frac (23020618179519071623399579237447734279840022645291577007328994970479661105915070493906843113448105823060830908550390081984787361) (300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001) := rfl
  have hBridge2 : q11EdgeS004G032082P00LogP5 = N3.frac (13648894747318153984207476978043225769002444914176261139136295449665658741654495178239191850217980963498801) (1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249) := rfl
  have hBridge3 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hInt4 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge8 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge10 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge9.trans hBridge8
  have hInt11 : (1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13648894747318153984207476978043225769002444914176261139136295449665658741654495178239191850217980963498801 : Int) * (1686628742158213960561 : Int) * (300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001 : Int) = (23020618179519071623399579237447734279840022645291577007328994970479661105915070493906843113448105823060830908550390081984787361 : Int) * 1160134485365575241681366189312691037993064616032309923471115713366948612139657902569681294655601512715365897976851249 * 258762695988314327995249 := rfl
  have hBridge15 : (q11EdgeS004G032082P00LogP5 * (q11EdgeS004G032082P00LogY ^ 2)) = N3.frac (23020618179519071623399579237447734279840022645291577007328994970479661105915070493906843113448105823060830908550390081984787361) (300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23020618179519071623399579237447734279840022645291577007328994970479661105915070493906843113448105823060830908550390081984787361 : Int) * 300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001 = (23020618179519071623399579237447734279840022645291577007328994970479661105915070493906843113448105823060830908550390081984787361 : Int) * 300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001 := rfl
  have hBridge19 : (q11EdgeS004G032082P00LogP5 * (q11EdgeS004G032082P00LogY ^ 2)) = q11EdgeS004G032082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00LogY ^ 2) 5 q11EdgeS004G032082P00LogP5 q11EdgeS004G032082P00LogP6 q11EdgeS004G032082P00LogP5_exact hBridge19
def q11EdgeS004G032082P00LogPositive : QI := ⟨((1346322579489 : Rat) / 1099511627776), ((1346322579491 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P00LogPositive_exact : logPos q11EdgeS004G032082P00LogArgument q11EdgeS004G032082P00LogK = q11EdgeS004G032082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G032082P00LogArgument q11EdgeS004G032082P00LogK q11EdgeS004G032082P00LogDown q11EdgeS004G032082P00LogUp q11EdgeS004G032082P00LogY q11EdgeS004G032082P00LogH0 q11EdgeS004G032082P00LogP6 q11EdgeS004G032082P00LogPositive
    q11EdgeS004G032082P00LogDown_exact q11EdgeS004G032082P00LogUp_exact q11EdgeS004G032082P00LogY_exact q11EdgeS004G032082P00LogH0_exact q11EdgeS004G032082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P00LogDown = N3.frac (233809321113) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G032082P00LogUp = N3.frac (935237284453) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082P00LogY = N3.frac (-41068585831) (508687228057) := rfl
  have hBridge7 : q11EdgeS004G032082P00LogH0 = N3.frac (575519172447262399584710072151558910278402679668036350918198786155640283335841809209052942258722398404288402384680611316) (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255) := rfl
  have hBridge8 : q11EdgeS004G032082P00LogP6 = N3.frac (23020618179519071623399579237447734279840022645291577007328994970479661105915070493906843113448105823060830908550390081984787361) (300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (233809321113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233809321112 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G032082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (508687228057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508687228056 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-41068585831 : Int) * 1 < (0 : Int) * 508687228057 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41068585830 rfl
  have hBridge16 : q11EdgeS004G032082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G032082P00LogY) = N3.frac (41068585831) (508687228057) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-41068585831) (508687228057))
  have hInt18 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-41068585831 : Int) * (575519172447262399584710072151558910278402679668036350918198786155640283335841809209052942258722398404288402384680611316 : Int) * (292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535 : Int) = (-23635758531036486178323684353406499947221408555527149464912082509152927500939178340140316981375427827268695691813120765352695863596 : Int) * 508687228057 * 574266570255959744632276263709782063806566984935993412118202278116639563009130661771992240854522748794106119498541368255 := rfl
  have hBridge22 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0) = N3.frac (-23635758531036486178323684353406499947221408555527149464912082509152927500939178340140316981375427827268695691813120765352695863596) (292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-23635758531036486178323684353406499947221408555527149464912082509152927500939178340140316981375427827268695691813120765352695863596 : Int) * (292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535 : Int) = (-47271517062072972356647368706812999894442817111054298929824165018305855001878356680280633962750855654537391383626241530705391727192 : Int) * 1 * 292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0)) = N3.frac (-47271517062072972356647368706812999894442817111054298929824165018305855001878356680280633962750855654537391383626241530705391727192) (292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152707665325993877786146615756042729225480650339283920003031687215982776910974899488708318055082346022967586118443521487723749760603988532818128083040057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41068585831 : Int) * (23020618179519071623399579237447734279840022645291577007328994970479661105915070493906843113448105823060830908550390081984787361 : Int) * (152707665325993877786146615756042729225480650339283920003031687215982776910974899488708318055082346022967586118443521487723749760603988532818128083040057 : Int) = (945424233588257959267022127922407804648090942957140798346836946000111273368065454375428748922894804358744633301979406870523366571512481991 : Int) * 508687228057 * 300199527142211844050939176804217298232697645673974252405675014959996796023852759510110426367941071482917092315746616751553653330107651716001 := rfl
  have hBridge32 : ((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) = N3.frac (945424233588257959267022127922407804648090942957140798346836946000111273368065454375428748922894804358744633301979406870523366571512481991) (152707665325993877786146615756042729225480650339283920003031687215982776910974899488708318055082346022967586118443521487723749760603988532818128083040057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (508687228057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-41068585831 : Int) * (-41068585831 : Int) * (258762695988314327995249 : Int) = (1686628742158213960561 : Int) * 508687228057 * 508687228057 := rfl
  have hBridge37 : (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) = N3.frac (1686628742158213960561) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G032082P00LogY ^ 2) = (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogY) := pow_two q11EdgeS004G032082P00LogY
  have hBridge39 : (q11EdgeS004G032082P00LogY ^ 2) = N3.frac (1686628742158213960561) (258762695988314327995249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 258762695988314327995249 - (1686628742158213960561 : Int) * 1) * (258762695988314327995249 : Int) = (257076067246156114034688 : Int) * 1 * 258762695988314327995249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2)) = N3.frac (257076067246156114034688) (258762695988314327995249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (152707665325993877786146615756042729225480650339283920003031687215982776910974899488708318055082346022967586118443521487723749760603988532818128083040057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (258762695988314327995249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (151712308802508243796652852912789958402342629743823536708628565321607096704960779495701995814153019329767171753904468640002990032931840714503991836278784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (257076067246156114034688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (945424233588257959267022127922407804648090942957140798346836946000111273368065454375428748922894804358744633301979406870523366571512481991 : Int) * 258762695988314327995249 * (151712308802508243796652852912789958402342629743823536708628565321607096704960779495701995814153019329767171753904468640002990032931840714503991836278784 : Int) = (945424233588257959267022127922407804648090942957140798346836946000111273368065454375428748922894804358744633301979406870523366571512481991 : Int) * 152707665325993877786146615756042729225480650339283920003031687215982776910974899488708318055082346022967586118443521487723749760603988532818128083040057 * (257076067246156114034688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2))) = N3.frac (945424233588257959267022127922407804648090942957140798346836946000111273368065454375428748922894804358744633301979406870523366571512481991) (151712308802508243796652852912789958402342629743823536708628565321607096704960779495701995814153019329767171753904468640002990032931840714503991836278784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (151712308802508243796652852912789958402342629743823536708628565321607096704960779495701995814153019329767171753904468640002990032931840714503991836278784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (75856154401254121898326426456394979201171314871911768354314282660803548352480389747850997907076509664883585876952234320001495016465920357251995918139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (945424233588257959267022127922407804648090942957140798346836946000111273368065454375428748922894804358744633301979406870523366571512481991 : Int) * (75856154401254121898326426456394979201171314871911768354314282660803548352480389747850997907076509664883585876952234320001495016465920357251995918139392 : Int) = (945424233588257959267022127922407804648090942957140798346836946000111273368065454375428748922894804358744633301979406870523366571512481991 : Int) * 1 * 151712308802508243796652852912789958402342629743823536708628565321607096704960779495701995814153019329767171753904468640002990032931840714503991836278784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2)))) = N3.frac (945424233588257959267022127922407804648090942957140798346836946000111273368065454375428748922894804358744633301979406870523366571512481991) (75856154401254121898326426456394979201171314871911768354314282660803548352480389747850997907076509664883585876952234320001495016465920357251995918139392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G032082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G032082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G032082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G032082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((935237284453 : Int) * 274877906944 - (233809321113 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G032082P00LogUp - q11EdgeS004G032082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (935237284452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (233809321113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (935237284452 : Int) = (1 : Int) * 1099511627776 * (233809321113 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G032082P00LogUp - q11EdgeS004G032082P00LogDown) / q11EdgeS004G032082P00LogDown) = N3.frac (1) (935237284452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (75856154401254121898326426456394979201171314871911768354314282660803548352480389747850997907076509664883585876952234320001495016465920357251995918139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1390696164022992234802651151700574618688140772651715753162428515448065053128807145377268294963069343856199074410790962533360741968541873216286591832555520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-47271517062072972356647368706812999894442817111054298929824165018305855001878356680280633962750855654537391383626241530705391727192 : Int) * 75856154401254121898326426456394979201171314871911768354314282660803548352480389747850997907076509664883585876952234320001495016465920357251995918139392 - (945424233588257959267022127922407804648090942957140798346836946000111273368065454375428748922894804358744633301979406870523366571512481991 : Int) * 292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535) * (1390696164022992234802651151700574618688140772651715753162428515448065053128807145377268294963069343856199074410790962533360741968541873216286591832555520 : Int) = (-225043994427374509536337282815128927473020279026613451814135148543769301129821378237318309252581923504951165855451665546812642156902520456061949582926059 : Int) * 292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535 * 75856154401254121898326426456394979201171314871911768354314282660803548352480389747850997907076509664883585876952234320001495016465920357251995918139392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2))))) = N3.frac (-225043994427374509536337282815128927473020279026613451814135148543769301129821378237318309252581923504951165855451665546812642156902520456061949582926059) (1390696164022992234802651151700574618688140772651715753162428515448065053128807145377268294963069343856199074410790962533360741968541873216286591832555520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G032082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1390696164022992234802651151700574618688140772651715753162428515448065053128807145377268294963069343856199074410790962533360741968541873216286591832555520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (132627121355342124443307032747323476666273190751239371601336337609106545746689524209715680595690664659137637559012504819236826130727946588162097152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-225043994427374509536337282815128927473020279026613451814135148543769301129821378237318309252581923504951165855451665546812642156902520456061949582926059 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1390696164022992234802651151700574618688140772651715753162428515448065053128807145377268294963069343856199074410790962533360741968541873216286591832555520) * (132627121355342124443307032747323476666273190751239371601336337609106545746689524209715680595690664659137637559012504819236826130727946588162097152000000000000000000000 : Int) = (162398362711788380015578504817237825900581283014541424966805317333793126832882482725448391171486617032474330397092941885104691623535370397608086259364746476910073413893 : Int) * 1390696164022992234802651151700574618688140772651715753162428515448065053128807145377268294963069343856199074410790962533360741968541873216286591832555520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2))))) + ((q11EdgeS004G032082P00LogK : Rat) * L2.lo)) = N3.frac (162398362711788380015578504817237825900581283014541424966805317333793126832882482725448391171486617032474330397092941885104691623535370397608086259364746476910073413893) (132627121355342124443307032747323476666273190751239371601336337609106545746689524209715680595690664659137637559012504819236826130727946588162097152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (75856154401254121898326426456394979201171314871911768354314282660803548352480389747850997907076509664883585876952234320001495016465920357251995918139392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-47271517062072972356647368706812999894442817111054298929824165018305855001878356680280633962750855654537391383626241530705391727192 : Int) * 75856154401254121898326426456394979201171314871911768354314282660803548352480389747850997907076509664883585876952234320001495016465920357251995918139392 + (945424233588257959267022127922407804648090942957140798346836946000111273368065454375428748922894804358744633301979406870523366571512481991 : Int) * 292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535) * (4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560 : Int) = (-675131983282019531943317140069867409984989372221329065438680160143489751325404122471884440557764473352471979137875534730774708735951803797862982375759167 : Int) * 292122069789304607481170197360765781553339265400382564378021549689175969834894470118120748758799086075721981346813807472380005130535 * 75856154401254121898326426456394979201171314871911768354314282660803548352480389747850997907076509664883585876952234320001495016465920357251995918139392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2))))) = N3.frac (-675131983282019531943317140069867409984989372221329065438680160143489751325404122471884440557764473352471979137875534730774708735951803797862982375759167) (4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935237284452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-675131983282019531943317140069867409984989372221329065438680160143489751325404122471884440557764473352471979137875534730774708735951803797862982375759167 : Int) * 935237284452 + (1 : Int) * 4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560) * (4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560 : Int) = (-675131983277558537325770854204218546221525000504751386418280844730539645949054790007422380935476196471056602544346948457093331538102514747836457803373887 : Int) * 4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560 * 935237284452 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2))))) + ((q11EdgeS004G032082P00LogUp - q11EdgeS004G032082P00LogDown) / q11EdgeS004G032082P00LogDown)) = N3.frac (-675131983277558537325770854204218546221525000504751386418280844730539645949054790007422380935476196471056602544346948457093331538102514747836457803373887) (4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G032082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (397881364066026373329921098241970429998819572253718114804009012827319637240068572629147041787071993977412912677037514457710478392183839764486291456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-675131983277558537325770854204218546221525000504751386418280844730539645949054790007422380935476196471056602544346948457093331538102514747836457803373887 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560) * (397881364066026373329921098241970429998819572253718114804009012827319637240068572629147041787071993977412912677037514457710478392183839764486291456000000000000000000000 : Int) = (487195088135800491541675811695337801509112293818756684638599302138773193818748605917626772286608213916718922510685951533312597569873478784257741462917804078337806105841 : Int) * 4172088492068976704407953455101723856064422317955147259487285546344195159386421436131804884889208031568597223232372887600082225905625619648859775497666560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2))))) + ((q11EdgeS004G032082P00LogUp - q11EdgeS004G032082P00LogDown) / q11EdgeS004G032082P00LogDown)) + ((q11EdgeS004G032082P00LogK : Rat) * L2.hi)) = N3.frac (487195088135800491541675811695337801509112293818756684638599302138773193818748605917626772286608213916718922510685951533312597569873478784257741462917804078337806105841) (397881364066026373329921098241970429998819572253718114804009012827319637240068572629147041787071993977412912677037514457710478392183839764486291456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (132627121355342124443307032747323476666273190751239371601336337609106545746689524209715680595690664659137637559012504819236826130727946588162097152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1346322579489 : Int) * 132627121355342124443307032747323476666273190751239371601336337609106545746689524209715680595690664659137637559012504819236826130727946588162097152000000000000000000000 ≤ (162398362711788380015578504817237825900581283014541424966805317333793126832882482725448391171486617032474330397092941885104691623535370397608086259364746476910073413893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70856504356427599926281874042995051341853945428130618810621570145820287135432181560158109768302535108012042610062030464839121910539870593890807208956018081153803091968 rfl
  have hInt115 : (162398362711788380015578504817237825900581283014541424966805317333793126832882482725448391171486617032474330397092941885104691623535370397608086259364746476910073413893 : Int) * 1099511627776 < ((1346322579489 : Int)+1) * 132627121355342124443307032747323476666273190751239371601336337609106545746689524209715680595690664659137637559012504819236826130727946588162097152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61770616998914524517025158704328425324419245323108752790714767463286258611257342649557570827388129551125594948950474354397704220188075994271289943043981918846196908031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2))))) + ((q11EdgeS004G032082P00LogK : Rat) * L2.lo))) = N3.frac (1346322579489) 1099511627776 := root129_rdn_cert (1346322579489 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (397881364066026373329921098241970429998819572253718114804009012827319637240068572629147041787071993977412912677037514457710478392183839764486291456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1346322579491 : Int)-1) * 397881364066026373329921098241970429998819572253718114804009012827319637240068572629147041787071993977412912677037514457710478392183839764486291456000000000000000000000 < (487195088135800491541675811695337801509112293818756684638599302138773193818748605917626772286608213916718922510685951533312597569873478784257741462917804078337806105841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293362179859777676723590831154003301710140381194043032334680627546436113264902110411896623535341598601851568525037454931555550435012832036254467224652611833909651439615 rfl
  have hInt119 : (487195088135800491541675811695337801509112293818756684638599302138773193818748605917626772286608213916718922510685951533312597569873478784257741462917804078337806105841 : Int) * 1099511627776 ≤ (1346322579491 : Int) * 397881364066026373329921098241970429998819572253718114804009012827319637240068572629147041787071993977412912677037514457710478392183839764486291456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104519184206248696606330267087967128288679191059675082469328385280883523975166462217250418251730395375561344152000059526154927957171007728231824231347388166090348560384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2))))) + ((q11EdgeS004G032082P00LogUp - q11EdgeS004G032082P00LogDown) / q11EdgeS004G032082P00LogDown)) + ((q11EdgeS004G032082P00LogK : Rat) * L2.hi))) = N3.frac (1346322579491) 1099511627776 := root129_rup_cert (1346322579491 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G032082P00LogPositive.lo = N3.frac (1346322579489) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G032082P00LogPositive.hi = N3.frac (1346322579491) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1346322579489 : Int) * 1099511627776 = (1346322579489 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2))))) + ((q11EdgeS004G032082P00LogK : Rat) * L2.lo))) = q11EdgeS004G032082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1346322579491 : Int) * 1099511627776 = (1346322579491 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G032082P00LogY * q11EdgeS004G032082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G032082P00LogY) * q11EdgeS004G032082P00LogP6) / ((1 : Rat) - (q11EdgeS004G032082P00LogY ^ 2))))) + ((q11EdgeS004G032082P00LogUp - q11EdgeS004G032082P00LogDown) / q11EdgeS004G032082P00LogDown)) + ((q11EdgeS004G032082P00LogK : Rat) * L2.hi))) = q11EdgeS004G032082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G032082P00LogValue : QI := ⟨((1346322579489 : Rat) / 1099511627776), ((1346322579491 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G032082P00LogValue_exact : logI q11EdgeS004G032082P00LogArgument = q11EdgeS004G032082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G032082P00LogArgument q11EdgeS004G032082P00LogK q11EdgeS004G032082P00LogPositive q11EdgeS004G032082P00LogValue q11EdgeS004G032082P00LogK_exact q11EdgeS004G032082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P00LogArgument = N3.frac (556547654749005576350932231762274209715761) (163576299827997588403941811966794025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (163576299827997588403941811966794025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163576299827997588403941811966794024999999 rfl
  have hInt7 : (0 : Int) * 163576299827997588403941811966794025000000 < (556547654749005576350932231762274209715761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556547654749005576350932231762274209715760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G032082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P00LogPositive.lo = N3.frac (1346322579489) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G032082P00LogPositive.hi = N3.frac (1346322579491) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G032082P00LogValue.lo = N3.frac (1346322579489) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G032082P00LogValue.hi = N3.frac (1346322579491) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1346322579489 : Int) * 1099511627776 = (1346322579489 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G032082P00LogPositive.lo = q11EdgeS004G032082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1346322579491 : Int) * 1099511627776 = (1346322579491 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G032082P00LogPositive.hi = q11EdgeS004G032082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G032082P00AtanMagnitude : Rat := ((637078342942068653319 : Rat) / 388173723612500000000)
def q11EdgeS004G032082P00AtanReduced : Rat := ((388173723612500000000 : Rat) / 637078342942068653319)
def q11EdgeS004G032082P00AtanRatio : Rat := ((139269104282931346681 : Rat) / 1662330409496637306638)
def q11EdgeS004G032082P00AtanDown : Rat := ((11514558017 : Rat) / 137438953472)
def q11EdgeS004G032082P00AtanUp : Rat := ((92116464137 : Rat) / 1099511627776)
def q11EdgeS004G032082P00AtanIndex : Nat := 2
theorem q11EdgeS004G032082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G032082P00AtanArgument = q11EdgeS004G032082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G032082P00AtanArgument = N3.frac (637078342942068653319) (388173723612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (0 : Int) * 388173723612500000000 ≤ (637078342942068653319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 637078342942068653319 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G032082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G032082P00AtanMagnitude = N3.frac (637078342942068653319) (388173723612500000000) := rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (637078342942068653319 : Int) * 388173723612500000000 = (637078342942068653319 : Int) * 388173723612500000000 := rfl
  have hBridge11 : q11EdgeS004G032082P00AtanArgument = q11EdgeS004G032082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G032082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G032082P00AtanMagnitude = q11EdgeS004G032082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G032082P00AtanMagnitude = N3.frac (637078342942068653319) (388173723612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt5 : (1 : Int) * 388173723612500000000 < (637078342942068653319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248904619329568653318 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G032082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (388173723612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637078342942068653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (637078342942068653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 388173723612500000000 * (637078342942068653319 : Int) = (388173723612500000000 : Int) * 1 * (637078342942068653319 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G032082P00AtanMagnitude) = N3.frac (388173723612500000000) (637078342942068653319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G032082P00AtanReduced = N3.frac (388173723612500000000) (637078342942068653319) := rfl
  have hInt14 : (637078342942068653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (637078342942068653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (388173723612500000000 : Int) * 637078342942068653319 = (388173723612500000000 : Int) * 637078342942068653319 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G032082P00AtanMagnitude) = q11EdgeS004G032082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G032082P00AtanIndex_exact : atIdx q11EdgeS004G032082P00AtanReduced = q11EdgeS004G032082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G032082P00AtanReduced = N3.frac (388173723612500000000) (637078342942068653319) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (637078342942068653319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637078342942068653318 rfl
  have hInt12 : (1 : Int) * 637078342942068653319 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2468311445957931346681 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (637078342942068653319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637078342942068653318 rfl
  have hInt24 : (3 : Int) * 637078342942068653319 ≤ (388173723612500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1194154760073794040043 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G032082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (637078342942068653319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637078342942068653318 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (388173723612500000000 : Int) * 8 < (5 : Int) * 637078342942068653319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80001925810343266594 rfl
  have hBridge37 : q11EdgeS004G032082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G032082P00AtanIndex]
theorem q11EdgeS004G032082P00AtanRatio_exact : (q11EdgeS004G032082P00AtanReduced - (q11EdgeS004G032082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G032082P00AtanReduced * ((q11EdgeS004G032082P00AtanIndex : Rat) / 4)) = q11EdgeS004G032082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G032082P00AtanReduced = N3.frac (388173723612500000000) (637078342942068653319) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G032082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G032082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G032082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G032082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (637078342942068653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1274156685884137306638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((388173723612500000000 : Int) * 2 - (1 : Int) * 637078342942068653319) * (1274156685884137306638 : Int) = (139269104282931346681 : Int) * 637078342942068653319 * 2 := rfl
  have hBridge16 : (q11EdgeS004G032082P00AtanReduced - ((q11EdgeS004G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (139269104282931346681) (1274156685884137306638) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (637078342942068653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (637078342942068653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388173723612500000000 : Int) * (1 : Int) * (637078342942068653319 : Int) = (194086861806250000000 : Int) * 637078342942068653319 * 2 := rfl
  have hBridge22 : (q11EdgeS004G032082P00AtanReduced * ((q11EdgeS004G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (194086861806250000000) (637078342942068653319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (637078342942068653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (637078342942068653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 637078342942068653319 + (194086861806250000000 : Int) * 1) * (637078342942068653319 : Int) = (831165204748318653319 : Int) * 1 * 637078342942068653319 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G032082P00AtanReduced * ((q11EdgeS004G032082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (831165204748318653319) (637078342942068653319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1274156685884137306638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (637078342942068653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1662330409496637306638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (831165204748318653319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (139269104282931346681 : Int) * 637078342942068653319 * (1662330409496637306638 : Int) = (139269104282931346681 : Int) * 1274156685884137306638 * (831165204748318653319 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P00AtanReduced - ((q11EdgeS004G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P00AtanReduced * ((q11EdgeS004G032082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (139269104282931346681) (1662330409496637306638) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G032082P00AtanRatio = N3.frac (139269104282931346681) (1662330409496637306638) := rfl
  have hInt35 : (1662330409496637306638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1662330409496637306638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (139269104282931346681 : Int) * 1662330409496637306638 = (139269104282931346681 : Int) * 1662330409496637306638 := rfl
  have hBridge38 : ((q11EdgeS004G032082P00AtanReduced - ((q11EdgeS004G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G032082P00AtanReduced * ((q11EdgeS004G032082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G032082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G032082P00AtanDown_exact : rdn q11EdgeS004G032082P00AtanRatio = q11EdgeS004G032082P00AtanDown := by
  have hBridge1 : q11EdgeS004G032082P00AtanRatio = N3.frac (139269104282931346681) (1662330409496637306638) := rfl
  have hInt2 : 0 < (1662330409496637306638 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92116464136 : Int) * 1662330409496637306638 ≤ (139269104282931346681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452153972563123276688 rfl
  have hInt4 : (139269104282931346681 : Int) * 1099511627776 < ((92116464136 : Int)+1) * 1662330409496637306638 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1210176436933514029949 rfl
  have hBridge5 : (rdn q11EdgeS004G032082P00AtanRatio) = N3.frac (92116464136) 1099511627776 := root129_rdn_cert (92116464136 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92116464136 : Int) * 137438953472 = (11514558017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G032082P00AtanRatio) = q11EdgeS004G032082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G032082P00AtanUp_exact : rup q11EdgeS004G032082P00AtanRatio = q11EdgeS004G032082P00AtanUp := by
  have hBridge1 : q11EdgeS004G032082P00AtanRatio = N3.frac (139269104282931346681) (1662330409496637306638) := rfl
  have hInt2 : 0 < (1662330409496637306638 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92116464137 : Int)-1) * 1662330409496637306638 < (139269104282931346681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452153972563123276687 rfl
  have hInt4 : (139269104282931346681 : Int) * 1099511627776 ≤ (92116464137 : Int) * 1662330409496637306638 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1210176436933514029950 rfl
  have hBridge5 : (rup q11EdgeS004G032082P00AtanRatio) = N3.frac (92116464137) 1099511627776 := root129_rup_cert (92116464137 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G032082P00AtanUp = N3.frac (92116464137) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92116464137 : Int) * 1099511627776 = (92116464137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G032082P00AtanRatio) = q11EdgeS004G032082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G032082P00AtanH0 : Rat := ((8313590111537161206152192052986178695820056529949118911494389763520571781285747466587642094033684080970850670577477 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G032082P00AtanH1 : Rat := ((146432342828316962905554365874867485685896915102112172008598179279004055360887287709605381947 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G032082P00AtanH2 : Rat := ((4647520443668041500242824480686373645050448198359841535398192561596997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G032082P00AtanH3 : Rat := ((35132644383424272445372239564660728882517444415 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G032082P00AtanH4 : Rat := ((206590859829322658652023 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G032082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G032082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G032082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G032082P00AtanP1 : Rat := ((132585046326858972289 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G032082P00AtanP2 : Rat := ((17578794509495339859736368353821269899521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G032082P00AtanP3 : Rat := ((2330685284411773779541942584652544116013570168312324353373569 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G032082P00AtanP4 : Rat := ((309014016407063506294090365988153062028863491299346799551309992765685233436029441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G032082P00AtanP5 : Rat := ((40970637680979273532632222650339369205121309125627285209240202909440514455684601678102929310007160449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G032082P00AtanP6 : Rat := ((5432093894973590832800489331163473982167746221463999324699043563746847492892162165947471213729095897889402001591267797761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G032082P00AtanH6_exact : hsum (-q11EdgeS004G032082P00AtanDown ^ 2) 6 0 = q11EdgeS004G032082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge8 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (-132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G032082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G032082P00AtanH5_exact : hsum (-q11EdgeS004G032082P00AtanDown ^ 2) 5 1 = q11EdgeS004G032082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge8 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (-132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-132585046326858972289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH6)) = q11EdgeS004G032082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P00AtanDown ^ 2) 5 0 q11EdgeS004G032082P00AtanH6 q11EdgeS004G032082P00AtanH5 q11EdgeS004G032082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7a15cf4f532cb11 : q11EdgeS004G032082P00AtanH4 = N3.frac (206590859829322658652023) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanH4_exact : hsum (-q11EdgeS004G032082P00AtanDown ^ 2) 4 2 = q11EdgeS004G032082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge8 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (-132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P00AtanH4 = N3.frac (206590859829322658652023) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c7a15cf4f532cb11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-132585046326858972289 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-132585046326858972289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH5) = N3.frac (-132585046326858972289) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-132585046326858972289 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206590859829322658652023 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH5)) = N3.frac (206590859829322658652023) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206590859829322658652023 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206590859829322658652023 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH5)) = q11EdgeS004G032082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P00AtanDown ^ 2) 4 1 q11EdgeS004G032082P00AtanH5 q11EdgeS004G032082P00AtanH4 q11EdgeS004G032082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a11e38950983982f : q11EdgeS004G032082P00AtanH3 = N3.frac (35132644383424272445372239564660728882517444415) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanH3_exact : hsum (-q11EdgeS004G032082P00AtanDown ^ 2) 3 3 = q11EdgeS004G032082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge8 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (-132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P00AtanH3 = N3.frac (35132644383424272445372239564660728882517444415) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a11e38950983982f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P00AtanH4 = N3.frac (206590859829322658652023) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c7a15cf4f532cb11
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-132585046326858972289 : Int) * (206590859829322658652023 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-27390858721176372974334025602039391850790647 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH4) = N3.frac (-27390858721176372974334025602039391850790647) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-27390858721176372974334025602039391850790647 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35132644383424272445372239564660728882517444415 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH4)) = N3.frac (35132644383424272445372239564660728882517444415) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35132644383424272445372239564660728882517444415 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35132644383424272445372239564660728882517444415 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH4)) = q11EdgeS004G032082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P00AtanDown ^ 2) 3 2 q11EdgeS004G032082P00AtanH4 q11EdgeS004G032082P00AtanH3 q11EdgeS004G032082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_73c1a48109d165ff : q11EdgeS004G032082P00AtanH2 = N3.frac (4647520443668041500242824480686373645050448198359841535398192561596997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanH2_exact : hsum (-q11EdgeS004G032082P00AtanDown ^ 2) 2 4 = q11EdgeS004G032082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge8 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (-132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P00AtanH2 = N3.frac (4647520443668041500242824480686373645050448198359841535398192561596997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_73c1a48109d165ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P00AtanH3 = N3.frac (35132644383424272445372239564660728882517444415) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a11e38950983982f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-132585046326858972289 : Int) * (35132644383424272445372239564660728882517444415 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4658063283161368836647176627955473831437414569062529390601582815935 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH3) = N3.frac (-4658063283161368836647176627955473831437414569062529390601582815935) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4658063283161368836647176627955473831437414569062529390601582815935 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4647520443668041500242824480686373645050448198359841535398192561596997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH3)) = N3.frac (4647520443668041500242824480686373645050448198359841535398192561596997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4647520443668041500242824480686373645050448198359841535398192561596997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4647520443668041500242824480686373645050448198359841535398192561596997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH3)) = q11EdgeS004G032082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P00AtanDown ^ 2) 2 3 q11EdgeS004G032082P00AtanH3 q11EdgeS004G032082P00AtanH2 q11EdgeS004G032082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_365873a9d9faadd7 : q11EdgeS004G032082P00AtanH1 = N3.frac (146432342828316962905554365874867485685896915102112172008598179279004055360887287709605381947) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanH1_exact : hsum (-q11EdgeS004G032082P00AtanDown ^ 2) 1 5 = q11EdgeS004G032082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge8 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (-132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P00AtanH1 = N3.frac (146432342828316962905554365874867485685896915102112172008598179279004055360887287709605381947) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_365873a9d9faadd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P00AtanH2 = N3.frac (4647520443668041500242824480686373645050448198359841535398192561596997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_73c1a48109d165ff
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-132585046326858972289 : Int) * (4647520443668041500242824480686373645050448198359841535398192561596997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-616191713328751446949057257184500315005959565647601084198209408765344715778580768008616133 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH2) = N3.frac (-616191713328751446949057257184500315005959565647601084198209408765344715778580768008616133) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-616191713328751446949057257184500315005959565647601084198209408765344715778580768008616133 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146432342828316962905554365874867485685896915102112172008598179279004055360887287709605381947 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH2)) = N3.frac (146432342828316962905554365874867485685896915102112172008598179279004055360887287709605381947) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146432342828316962905554365874867485685896915102112172008598179279004055360887287709605381947 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146432342828316962905554365874867485685896915102112172008598179279004055360887287709605381947 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH2)) = q11EdgeS004G032082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P00AtanDown ^ 2) 1 4 q11EdgeS004G032082P00AtanH2 q11EdgeS004G032082P00AtanH1 q11EdgeS004G032082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_48a210ec45dae892 : q11EdgeS004G032082P00AtanH0 = N3.frac (8313590111537161206152192052986178695820056529949118911494389763520571781285747466587642094033684080970850670577477) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanH0_exact : hsum (-q11EdgeS004G032082P00AtanDown ^ 2) 0 6 = q11EdgeS004G032082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge8 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (-132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G032082P00AtanH0 = N3.frac (8313590111537161206152192052986178695820056529949118911494389763520571781285747466587642094033684080970850670577477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_48a210ec45dae892
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G032082P00AtanH1 = N3.frac (146432342828316962905554365874867485685896915102112172008598179279004055360887287709605381947) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_365873a9d9faadd7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-132585046326858972289 : Int) * (146432342828316962905554365874867485685896915102112172008598179279004055360887287709605381947 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-19414738957642899716147421317875371233245262785425320954391770031150993264901628172516144075216840378939733866683 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH1) = N3.frac (-19414738957642899716147421317875371233245262785425320954391770031150993264901628172516144075216840378939733866683) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-19414738957642899716147421317875371233245262785425320954391770031150993264901628172516144075216840378939733866683 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8313590111537161206152192052986178695820056529949118911494389763520571781285747466587642094033684080970850670577477 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH1)) = N3.frac (8313590111537161206152192052986178695820056529949118911494389763520571781285747466587642094033684080970850670577477) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8313590111537161206152192052986178695820056529949118911494389763520571781285747466587642094033684080970850670577477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8313590111537161206152192052986178695820056529949118911494389763520571781285747466587642094033684080970850670577477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G032082P00AtanDown ^ 2)) * q11EdgeS004G032082P00AtanH1)) = q11EdgeS004G032082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G032082P00AtanDown ^ 2) 0 5 q11EdgeS004G032082P00AtanH1 q11EdgeS004G032082P00AtanH0 q11EdgeS004G032082P00AtanH1_exact hBridge33
theorem q11EdgeS004G032082P00AtanP0_exact : (q11EdgeS004G032082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G032082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G032082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G032082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b4cd1254e6000939 : q11EdgeS004G032082P00AtanP1 = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanP1_exact : (q11EdgeS004G032082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G032082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G032082P00AtanP1 = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b4cd1254e6000939
  have hBridge2 : q11EdgeS004G032082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge10 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (132585046326858972289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P00AtanP0 * (q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132585046326858972289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (132585046326858972289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P00AtanP0 * (q11EdgeS004G032082P00AtanDown ^ 2)) = q11EdgeS004G032082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00AtanDown ^ 2) 0 q11EdgeS004G032082P00AtanP0 q11EdgeS004G032082P00AtanP1 q11EdgeS004G032082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dadebf9b276f3c99 : q11EdgeS004G032082P00AtanP2 = N3.frac (17578794509495339859736368353821269899521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanP2_exact : (q11EdgeS004G032082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G032082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G032082P00AtanP2 = N3.frac (17578794509495339859736368353821269899521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dadebf9b276f3c99
  have hBridge2 : q11EdgeS004G032082P00AtanP1 = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b4cd1254e6000939
  have hBridge3 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge10 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132585046326858972289 : Int) * (132585046326858972289 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (17578794509495339859736368353821269899521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P00AtanP1 * (q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (17578794509495339859736368353821269899521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17578794509495339859736368353821269899521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (17578794509495339859736368353821269899521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P00AtanP1 * (q11EdgeS004G032082P00AtanDown ^ 2)) = q11EdgeS004G032082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00AtanDown ^ 2) 1 q11EdgeS004G032082P00AtanP1 q11EdgeS004G032082P00AtanP2 q11EdgeS004G032082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_27cdf737cbee0db2 : q11EdgeS004G032082P00AtanP3 = N3.frac (2330685284411773779541942584652544116013570168312324353373569) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanP3_exact : (q11EdgeS004G032082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G032082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G032082P00AtanP3 = N3.frac (2330685284411773779541942584652544116013570168312324353373569) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_27cdf737cbee0db2
  have hBridge2 : q11EdgeS004G032082P00AtanP2 = N3.frac (17578794509495339859736368353821269899521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dadebf9b276f3c99
  have hBridge3 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge10 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17578794509495339859736368353821269899521 : Int) * (132585046326858972289 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2330685284411773779541942584652544116013570168312324353373569 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P00AtanP2 * (q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (2330685284411773779541942584652544116013570168312324353373569) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2330685284411773779541942584652544116013570168312324353373569 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2330685284411773779541942584652544116013570168312324353373569 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P00AtanP2 * (q11EdgeS004G032082P00AtanDown ^ 2)) = q11EdgeS004G032082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00AtanDown ^ 2) 2 q11EdgeS004G032082P00AtanP2 q11EdgeS004G032082P00AtanP3 q11EdgeS004G032082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b0f87723d1456eb2 : q11EdgeS004G032082P00AtanP4 = N3.frac (309014016407063506294090365988153062028863491299346799551309992765685233436029441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanP4_exact : (q11EdgeS004G032082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G032082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G032082P00AtanP4 = N3.frac (309014016407063506294090365988153062028863491299346799551309992765685233436029441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b0f87723d1456eb2
  have hBridge2 : q11EdgeS004G032082P00AtanP3 = N3.frac (2330685284411773779541942584652544116013570168312324353373569) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_27cdf737cbee0db2
  have hBridge3 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge10 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2330685284411773779541942584652544116013570168312324353373569 : Int) * (132585046326858972289 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (309014016407063506294090365988153062028863491299346799551309992765685233436029441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P00AtanP3 * (q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (309014016407063506294090365988153062028863491299346799551309992765685233436029441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (309014016407063506294090365988153062028863491299346799551309992765685233436029441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (309014016407063506294090365988153062028863491299346799551309992765685233436029441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P00AtanP3 * (q11EdgeS004G032082P00AtanDown ^ 2)) = q11EdgeS004G032082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00AtanDown ^ 2) 3 q11EdgeS004G032082P00AtanP3 q11EdgeS004G032082P00AtanP4 q11EdgeS004G032082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_56dc74bc06c8700b : q11EdgeS004G032082P00AtanP5 = N3.frac (40970637680979273532632222650339369205121309125627285209240202909440514455684601678102929310007160449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanP5_exact : (q11EdgeS004G032082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G032082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G032082P00AtanP5 = N3.frac (40970637680979273532632222650339369205121309125627285209240202909440514455684601678102929310007160449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_56dc74bc06c8700b
  have hBridge2 : q11EdgeS004G032082P00AtanP4 = N3.frac (309014016407063506294090365988153062028863491299346799551309992765685233436029441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b0f87723d1456eb2
  have hBridge3 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge10 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (309014016407063506294090365988153062028863491299346799551309992765685233436029441 : Int) * (132585046326858972289 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (40970637680979273532632222650339369205121309125627285209240202909440514455684601678102929310007160449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P00AtanP4 * (q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (40970637680979273532632222650339369205121309125627285209240202909440514455684601678102929310007160449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40970637680979273532632222650339369205121309125627285209240202909440514455684601678102929310007160449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (40970637680979273532632222650339369205121309125627285209240202909440514455684601678102929310007160449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P00AtanP4 * (q11EdgeS004G032082P00AtanDown ^ 2)) = q11EdgeS004G032082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00AtanDown ^ 2) 4 q11EdgeS004G032082P00AtanP4 q11EdgeS004G032082P00AtanP5 q11EdgeS004G032082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_381b82d48853ff17 : q11EdgeS004G032082P00AtanP6 = N3.frac (5432093894973590832800489331163473982167746221463999324699043563746847492892162165947471213729095897889402001591267797761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanP6_exact : (q11EdgeS004G032082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G032082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G032082P00AtanP6 = N3.frac (5432093894973590832800489331163473982167746221463999324699043563746847492892162165947471213729095897889402001591267797761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_381b82d48853ff17
  have hBridge2 : q11EdgeS004G032082P00AtanP5 = N3.frac (40970637680979273532632222650339369205121309125627285209240202909440514455684601678102929310007160449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_56dc74bc06c8700b
  have hBridge3 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11514558017 : Int) * (11514558017 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (132585046326858972289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G032082P00AtanDown ^ 2) = (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanDown) := pow_two q11EdgeS004G032082P00AtanDown
  have hBridge10 : (q11EdgeS004G032082P00AtanDown ^ 2) = N3.frac (132585046326858972289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40970637680979273532632222650339369205121309125627285209240202909440514455684601678102929310007160449 : Int) * (132585046326858972289 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (5432093894973590832800489331163473982167746221463999324699043563746847492892162165947471213729095897889402001591267797761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G032082P00AtanP5 * (q11EdgeS004G032082P00AtanDown ^ 2)) = N3.frac (5432093894973590832800489331163473982167746221463999324699043563746847492892162165947471213729095897889402001591267797761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5432093894973590832800489331163473982167746221463999324699043563746847492892162165947471213729095897889402001591267797761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (5432093894973590832800489331163473982167746221463999324699043563746847492892162165947471213729095897889402001591267797761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G032082P00AtanP5 * (q11EdgeS004G032082P00AtanDown ^ 2)) = q11EdgeS004G032082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G032082P00AtanDown ^ 2) 5 q11EdgeS004G032082P00AtanP5 q11EdgeS004G032082P00AtanP6 q11EdgeS004G032082P00AtanP5_exact hBridge19
def q11EdgeS004G032082P00AtanSeries : QI := ⟨((23507092284502601274423597073094313145735889474921003225198660675936482234908182617971610957895286507541150921200491985732303486084990843151486183223 : Rat) / (45045 * 2 ^ 481)), ((23507092284758819501423712276720665350623985118060457026029604302433505939445957233646274043301013628404694885317210840602982179173017726595326646473 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G032082P00AtanShifted : QI := ⟨((14677292834294552013197119607789223365316779888353271745586528877778262930002416136555541539699010829054421135925040972596694412183336980560000113644517684732214151 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2935458566863797377494491242010044989397379715341009576650948255131185708168426725277251206982999793938557993148404435641631734863439597766443598995744416036241637 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS004G032082P00AtanPositive : QI := ⟨((5490599837014797942334170727163581307046540581221973902397098001616368418821972675473144353952389919142491865588784295682291982658583508011728930240805526304505627 : Rat) / (859165191650390625 * 2 ^ 481)), ((27452999185098424586080295122654736545230939010095832562421537644736996056285536224982924673996584303083539175762931145327488083157227997229488339408190466618836089 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G032082P00AtanValue : QI := ⟨((1125421043267 : Rat) / 1099511627776), ((1125421043269 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_80f878ffb3fa16a4 : q11EdgeS004G032082P00AtanSeries.lo = N3.frac (23507092284502601274423597073094313145735889474921003225198660675936482234908182617971610957895286507541150921200491985732303486084990843151486183223) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_266f82dc42162255 : q11EdgeS004G032082P00AtanSeries.hi = N3.frac (23507092284758819501423712276720665350623985118060457026029604302433505939445957233646274043301013628404694885317210840602982179173017726595326646473) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanSeries_exact : atser q11EdgeS004G032082P00AtanRatio = q11EdgeS004G032082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G032082P00AtanRatio q11EdgeS004G032082P00AtanDown q11EdgeS004G032082P00AtanUp q11EdgeS004G032082P00AtanH0 q11EdgeS004G032082P00AtanP6 q11EdgeS004G032082P00AtanSeries
    q11EdgeS004G032082P00AtanDown_exact q11EdgeS004G032082P00AtanUp_exact q11EdgeS004G032082P00AtanH0_exact q11EdgeS004G032082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P00AtanDown = N3.frac (11514558017) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G032082P00AtanUp = N3.frac (92116464137) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G032082P00AtanH0 = N3.frac (8313590111537161206152192052986178695820056529949118911494389763520571781285747466587642094033684080970850670577477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_48a210ec45dae892
  have hBridge7 : q11EdgeS004G032082P00AtanP6 = N3.frac (5432093894973590832800489331163473982167746221463999324699043563746847492892162165947471213729095897889402001591267797761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_381b82d48853ff17
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (11514558017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11514558017 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G032082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11514558017 : Int) * (8313590111537161206152192052986178695820056529949118911494389763520571781285747466587642094033684080970850670577477 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (95727315668852143759721112725835692692149436306318827764434039102068533948627774059234173906982224902588185732207713809983109 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanH0) = N3.frac (95727315668852143759721112725835692692149436306318827764434039102068533948627774059234173906982224902588185732207713809983109) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11514558017 : Int) * (5432093894973590832800489331163473982167746221463999324699043563746847492892162165947471213729095897889402001591267797761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (62548160307464916327100580989671347278940537293179750901095958179173513357757796384374539064921081637204227196758579377902857199937 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanP6) = N3.frac (62548160307464916327100580989671347278940537293179750901095958179173513357757796384374539064921081637204227196758579377902857199937) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (62548160307464916327100580989671347278940537293179750901095958179173513357757796384374539064921081637204227196758579377902857199937 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (62548160307464916327100580989671347278940537293179750901095958179173513357757796384374539064921081637204227196758579377902857199937 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanP6) / (13 : Rat)) = N3.frac (62548160307464916327100580989671347278940537293179750901095958179173513357757796384374539064921081637204227196758579377902857199937) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((95727315668852143759721112725835692692149436306318827764434039102068533948627774059234173906982224902588185732207713809983109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (62548160307464916327100580989671347278940537293179750901095958179173513357757796384374539064921081637204227196758579377902857199937 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (23507092284502601274423597073094313145735889474921003225198660675936482234908182617971610957895286507541150921200491985732303486084990843151486183223 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanH0) - ((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanP6) / (13 : Rat))) = N3.frac (23507092284502601274423597073094313145735889474921003225198660675936482234908182617971610957895286507541150921200491985732303486084990843151486183223) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((95727315668852143759721112725835692692149436306318827764434039102068533948627774059234173906982224902588185732207713809983109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (62548160307464916327100580989671347278940537293179750901095958179173513357757796384374539064921081637204227196758579377902857199937 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (23507092284503034733174527804964459952762147897357646283122102411610226829898364290419180219424230223096870824296237811026777023040079709951881746633 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanH0) + ((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanP6) / (13 : Rat))) = N3.frac (23507092284503034733174527804964459952762147897357646283122102411610226829898364290419180219424230223096870824296237811026777023040079709951881746633) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((92116464137 : Int) * 137438953472 - (11514558017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G032082P00AtanUp - q11EdgeS004G032082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((23507092284503034733174527804964459952762147897357646283122102411610226829898364290419180219424230223096870824296237811026777023040079709951881746633 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (23507092284758819501423712276720665350623985118060457026029604302433505939445957233646274043301013628404694885317210840602982179173017726595326646473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanH0) + ((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P00AtanUp - q11EdgeS004G032082P00AtanDown)) = N3.frac (23507092284758819501423712276720665350623985118060457026029604302433505939445957233646274043301013628404694885317210840602982179173017726595326646473) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G032082P00AtanSeries.lo = N3.frac (23507092284502601274423597073094313145735889474921003225198660675936482234908182617971610957895286507541150921200491985732303486084990843151486183223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_80f878ffb3fa16a4
  have hBridge52 : q11EdgeS004G032082P00AtanSeries.hi = N3.frac (23507092284758819501423712276720665350623985118060457026029604302433505939445957233646274043301013628404694885317210840602982179173017726595326646473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_266f82dc42162255
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (23507092284502601274423597073094313145735889474921003225198660675936482234908182617971610957895286507541150921200491985732303486084990843151486183223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (23507092284502601274423597073094313145735889474921003225198660675936482234908182617971610957895286507541150921200491985732303486084990843151486183223 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanH0) - ((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanP6) / (13 : Rat))) = q11EdgeS004G032082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (23507092284758819501423712276720665350623985118060457026029604302433505939445957233646274043301013628404694885317210840602982179173017726595326646473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (23507092284758819501423712276720665350623985118060457026029604302433505939445957233646274043301013628404694885317210840602982179173017726595326646473 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanH0) + ((q11EdgeS004G032082P00AtanDown * q11EdgeS004G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G032082P00AtanUp - q11EdgeS004G032082P00AtanDown)) = q11EdgeS004G032082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4967292159f37c18 : q11EdgeS004G032082P00AtanShifted.lo = N3.frac (14677292834294552013197119607789223365316779888353271745586528877778262930002416136555541539699010829054421135925040972596694412183336980560000113644517684732214151) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aef4667bef8ddd80 : q11EdgeS004G032082P00AtanShifted.hi = N3.frac (2935458566863797377494491242010044989397379715341009576650948255131185708168426725277251206982999793938557993148404435641631734863439597766443598995744416036241637) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanShifted_exact : atanS q11EdgeS004G032082P00AtanReduced = q11EdgeS004G032082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G032082P00AtanReduced q11EdgeS004G032082P00AtanRatio q11EdgeS004G032082P00AtanIndex q11EdgeS004G032082P00AtanSeries q11EdgeS004G032082P00AtanShifted
    q11EdgeS004G032082P00AtanIndex_exact q11EdgeS004G032082P00AtanRatio_exact q11EdgeS004G032082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G032082P00AtanSeries.lo = N3.frac (23507092284502601274423597073094313145735889474921003225198660675936482234908182617971610957895286507541150921200491985732303486084990843151486183223) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_80f878ffb3fa16a4
  have hBridge9 : q11EdgeS004G032082P00AtanSeries.hi = N3.frac (23507092284758819501423712276720665350623985118060457026029604302433505939445957233646274043301013628404694885317210840602982179173017726595326646473) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_266f82dc42162255
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (23507092284502601274423597073094313145735889474921003225198660675936482234908182617971610957895286507541150921200491985732303486084990843151486183223 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (14677292834294552013197119607789223365316779888353271745586528877778262930002416136555541539699010829054421135925040972596694412183336980560000113644517684732214151 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G032082P00AtanSeries.lo) = N3.frac (14677292834294552013197119607789223365316779888353271745586528877778262930002416136555541539699010829054421135925040972596694412183336980560000113644517684732214151) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (23507092284758819501423712276720665350623985118060457026029604302433505939445957233646274043301013628404694885317210840602982179173017726595326646473 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2935458566863797377494491242010044989397379715341009576650948255131185708168426725277251206982999793938557993148404435641631734863439597766443598995744416036241637 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G032082P00AtanSeries.hi) = N3.frac (2935458566863797377494491242010044989397379715341009576650948255131185708168426725277251206982999793938557993148404435641631734863439597766443598995744416036241637) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G032082P00AtanShifted.lo = N3.frac (14677292834294552013197119607789223365316779888353271745586528877778262930002416136555541539699010829054421135925040972596694412183336980560000113644517684732214151) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4967292159f37c18
  have hBridge21 : q11EdgeS004G032082P00AtanShifted.hi = N3.frac (2935458566863797377494491242010044989397379715341009576650948255131185708168426725277251206982999793938557993148404435641631734863439597766443598995744416036241637) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aef4667bef8ddd80
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (14677292834294552013197119607789223365316779888353271745586528877778262930002416136555541539699010829054421135925040972596694412183336980560000113644517684732214151 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (14677292834294552013197119607789223365316779888353271745586528877778262930002416136555541539699010829054421135925040972596694412183336980560000113644517684732214151 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G032082P00AtanSeries.lo) = q11EdgeS004G032082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2935458566863797377494491242010044989397379715341009576650948255131185708168426725277251206982999793938557993148404435641631734863439597766443598995744416036241637 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2935458566863797377494491242010044989397379715341009576650948255131185708168426725277251206982999793938557993148404435641631734863439597766443598995744416036241637 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G032082P00AtanSeries.hi) = q11EdgeS004G032082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G032082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fad8432520b94834 : q11EdgeS004G032082P00AtanPositive.lo = N3.frac (5490599837014797942334170727163581307046540581221973902397098001616368418821972675473144353952389919142491865588784295682291982658583508011728930240805526304505627) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_279b72310d76b880 : q11EdgeS004G032082P00AtanPositive.hi = N3.frac (27452999185098424586080295122654736545230939010095832562421537644736996056285536224982924673996584303083539175762931145327488083157227997229488339408190466618836089) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G032082P00AtanPositive_exact : atanP q11EdgeS004G032082P00AtanMagnitude = q11EdgeS004G032082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G032082P00AtanMagnitude q11EdgeS004G032082P00AtanReduced q11EdgeS004G032082P00AtanShifted q11EdgeS004G032082P00AtanPositive
    q11EdgeS004G032082P00AtanReduced_exact q11EdgeS004G032082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P00AtanMagnitude = N3.frac (637078342942068653319) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (1 : Int) * 388173723612500000000 < (637078342942068653319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248904619329568653318 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G032082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G032082P00AtanShifted.lo = N3.frac (14677292834294552013197119607789223365316779888353271745586528877778262930002416136555541539699010829054421135925040972596694412183336980560000113644517684732214151) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4967292159f37c18
  have hBridge24 : q11EdgeS004G032082P00AtanShifted.hi = N3.frac (2935458566863797377494491242010044989397379715341009576650948255131185708168426725277251206982999793938557993148404435641631734863439597766443598995744416036241637) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aef4667bef8ddd80
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2935458566863797377494491242010044989397379715341009576650948255131185708168426725277251206982999793938557993148404435641631734863439597766443598995744416036241637 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (5490599837014797942334170727163581307046540581221973902397098001616368418821972675473144353952389919142491865588784295682291982658583508011728930240805526304505627 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082P00AtanShifted.hi) = N3.frac (5490599837014797942334170727163581307046540581221973902397098001616368418821972675473144353952389919142491865588784295682291982658583508011728930240805526304505627) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (14677292834294552013197119607789223365316779888353271745586528877778262930002416136555541539699010829054421135925040972596694412183336980560000113644517684732214151 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (27452999185098424586080295122654736545230939010095832562421537644736996056285536224982924673996584303083539175762931145327488083157227997229488339408190466618836089 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082P00AtanShifted.lo) = N3.frac (27452999185098424586080295122654736545230939010095832562421537644736996056285536224982924673996584303083539175762931145327488083157227997229488339408190466618836089) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G032082P00AtanPositive.lo = N3.frac (5490599837014797942334170727163581307046540581221973902397098001616368418821972675473144353952389919142491865588784295682291982658583508011728930240805526304505627) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fad8432520b94834
  have hBridge46 : q11EdgeS004G032082P00AtanPositive.hi = N3.frac (27452999185098424586080295122654736545230939010095832562421537644736996056285536224982924673996584303083539175762931145327488083157227997229488339408190466618836089) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_279b72310d76b880
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (5490599837014797942334170727163581307046540581221973902397098001616368418821972675473144353952389919142491865588784295682291982658583508011728930240805526304505627 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (5490599837014797942334170727163581307046540581221973902397098001616368418821972675473144353952389919142491865588784295682291982658583508011728930240805526304505627 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G032082P00AtanShifted.hi) = q11EdgeS004G032082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (27452999185098424586080295122654736545230939010095832562421537644736996056285536224982924673996584303083539175762931145327488083157227997229488339408190466618836089 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (27452999185098424586080295122654736545230939010095832562421537644736996056285536224982924673996584303083539175762931145327488083157227997229488339408190466618836089 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G032082P00AtanShifted.lo) = q11EdgeS004G032082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G032082P00AtanValue_exact : atanI q11EdgeS004G032082P00AtanArgument = q11EdgeS004G032082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G032082P00AtanArgument q11EdgeS004G032082P00AtanMagnitude q11EdgeS004G032082P00AtanPositive q11EdgeS004G032082P00AtanValue
    q11EdgeS004G032082P00AtanMagnitude_exact q11EdgeS004G032082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P00AtanArgument = N3.frac (637078342942068653319) (388173723612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (388173723612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388173723612499999999 rfl
  have hInt7 : (0 : Int) * 388173723612500000000 ≤ (637078342942068653319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 637078342942068653319 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G032082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G032082P00AtanPositive.lo = N3.frac (5490599837014797942334170727163581307046540581221973902397098001616368418821972675473144353952389919142491865588784295682291982658583508011728930240805526304505627) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fad8432520b94834
  have hBridge10 : q11EdgeS004G032082P00AtanPositive.hi = N3.frac (27452999185098424586080295122654736545230939010095832562421537644736996056285536224982924673996584303083539175762931145327488083157227997229488339408190466618836089) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_279b72310d76b880
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1125421043267 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (5490599837014797942334170727163581307046540581221973902397098001616368418821972675473144353952389919142491865588784295682291982658583508011728930240805526304505627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1602918982505897446779190398265214003933903226395693367488434697937261217855962984476585457452138563293421502716158781922198999944918163084170284523367785721495552 rfl
  have hInt13 : (5490599837014797942334170727163581307046540581221973902397098001616368418821972675473144353952389919142491865588784295682291982658583508011728930240805526304505627 : Int) * 1099511627776 < ((1125421043267 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3761276400527239686345506227102262506779506324703840685949779613522275142889899684831855262628999888889134806501819174022833274853419422808386515476632214278504447 rfl
  have hBridge14 : (rdn q11EdgeS004G032082P00AtanPositive.lo) = N3.frac (1125421043267) 1099511627776 := root129_rdn_cert (1125421043267 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1125421043269 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (27452999185098424586080295122654736545230939010095832562421537644736996056285536224982924673996584303083539175762931145327488083157227997229488339408190466618836089 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8060046533790937463261110465455621048481103816409920136837238864058611437186469750938574225176429697904008274612611082064053437465978230572556458721459158923608063 rfl
  have hInt17 : (27452999185098424586080295122654736545230939010095832562421537644736996056285536224982924673996584303083539175762931145327488083157227997229488339408190466618836089 : Int) * 1099511627776 ≤ (1125421043269 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18760930381374748202362372661381761505085943939087750130353832693239070366542843595603629375229262563008773271477278697661107936525709698890227541278540841076391936 rfl
  have hBridge18 : (rup q11EdgeS004G032082P00AtanPositive.hi) = N3.frac (1125421043269) 1099511627776 := root129_rup_cert (1125421043269 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G032082P00AtanValue.lo = N3.frac (1125421043267) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G032082P00AtanValue.hi = N3.frac (1125421043269) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125421043267 : Int) * 1099511627776 = (1125421043267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G032082P00AtanPositive.lo) = q11EdgeS004G032082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1125421043269 : Int) * 1099511627776 = (1125421043269 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G032082P00AtanPositive.hi) = q11EdgeS004G032082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G032082P00 : EV := ⟨⟨((408559968533 : Rat) / 1099511627776), ((408559968537 : Rat) / 1099511627776)⟩, ⟨((1346322579489 : Rat) / 2199023255552), ((1346322579491 : Rat) / 2199023255552)⟩, ⟨((1125421043267 : Rat) / 1099511627776), ((1125421043269 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G032082P00AtU_exact : edge q11EdgeS004G032082P00U q11EdgeS004G032082Y = q11EdgeS004G032082P00 := by
  refine q11Edge082_exact q11EdgeS004G032082P00U q11EdgeS004G032082Y q11EdgeS004G032082P00LogArgument q11EdgeS004G032082P00AtanArgument q11EdgeS004G032082P00LogValue q11EdgeS004G032082P00AtanValue q11EdgeS004G032082P00
    q11EdgeS004G032082P00LogArgument_exact q11EdgeS004G032082P00AtanArgument_exact q11EdgeS004G032082P00LogValue_exact q11EdgeS004G032082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G032082P00U = N3.frac (637078342942068653319) (404445669809923405000) := rfl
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
  have hInt18 : (0 : Int) * 404445669809923405000 ≤ (637078342942068653319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 637078342942068653319 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G032082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (80889133961984681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80889133961984680 rfl
  have hInt22 : (0 : Int) * 80889133961984681 ≤ (77634744722500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77634744722500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G032082P00LogValue.lo = N3.frac (1346322579489) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G032082P00LogValue.hi = N3.frac (1346322579491) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1346322579489 : Int) * (2199023255552 : Int) = (1346322579489 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.lo) = N3.frac (1346322579489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1346322579491 : Int) * (2199023255552 : Int) = (1346322579491 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.hi) = N3.frac (1346322579491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G032082P00AtanValue.lo = N3.frac (1125421043267) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G032082P00AtanValue.hi = N3.frac (1125421043269) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1346322579489 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-852700676063 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.lo) - (1 : Rat)) = N3.frac (-852700676063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (637078342942068653319 : Int) * (-852700676063 : Int) * (889385433519327007098860994560000 : Int) = (-543237133731797705128871268803097 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.lo) - (1 : Rat))) = N3.frac (-543237133731797705128871268803097) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77634744722500000 : Int) * (1125421043267 : Int) * (2779329479747896897183940608 : Int) = (2730367981230099137762734375 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G032082Y * q11EdgeS004G032082P00AtanValue.lo) = N3.frac (2730367981230099137762734375) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-543237133731797705128871268803097 : Int) * 2779329479747896897183940608 + (2730367981230099137762734375 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (330480620261834018955203731196903 : Int) * 889385433519327007098860994560000 * 2779329479747896897183940608 := rfl
  have hBridge57 : ((q11EdgeS004G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P00AtanValue.lo)) = N3.frac (330480620261834018955203731196903) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1346322579491 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-852700676061 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.hi) - (1 : Rat)) = N3.frac (-852700676061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (404445669809923405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (637078342942068653319 : Int) * (-852700676061 : Int) * (889385433519327007098860994560000 : Int) = (-543237133730523548442987131496459 : Int) * 404445669809923405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.hi) - (1 : Rat))) = N3.frac (-543237133730523548442987131496459) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (80889133961984681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (77634744722500000 : Int) * (1125421043269 : Int) * (2779329479747896897183940608 : Int) = (2730367981234951309307890625 : Int) * 80889133961984681 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G032082Y * q11EdgeS004G032082P00AtanValue.hi) = N3.frac (2730367981234951309307890625) (2779329479747896897183940608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2779329479747896897183940608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (889385433519327007098860994560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-543237133730523548442987131496459 : Int) * 2779329479747896897183940608 + (2730367981234951309307890625 : Int) * 889385433519327007098860994560000) * (889385433519327007098860994560000 : Int) = (330480620264660870535537868503541 : Int) * 889385433519327007098860994560000 * 2779329479747896897183940608 := rfl
  have hBridge77 : ((q11EdgeS004G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P00AtanValue.hi)) = N3.frac (330480620264660870535537868503541) (889385433519327007098860994560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (408559968533 : Int) * 889385433519327007098860994560000 ≤ (330480620261834018955203731196903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146444040920377756440886119497728 rfl
  have hInt80 : (330480620261834018955203731196903 : Int) * 1099511627776 < ((408559968533 : Int)+1) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742941392598949250657974875062271 rfl
  have hBridge81 : (rdn ((q11EdgeS004G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P00AtanValue.lo))) = N3.frac (408559968533) 1099511627776 := root129_rdn_cert (408559968533 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (889385433519327007098860994560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((408559968537 : Int)-1) * 889385433519327007098860994560000 < (330480620264660870535537868503541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586443922936742075146538965794815 rfl
  have hInt84 : (330480620264660870535537868503541 : Int) * 1099511627776 ≤ (408559968537 : Int) * 889385433519327007098860994560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302941510582584931952322028765184 rfl
  have hBridge85 : (rup ((q11EdgeS004G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P00AtanValue.hi))) = N3.frac (408559968537) 1099511627776 := root129_rup_cert (408559968537 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G032082P00.g.lo = N3.frac (408559968533) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (408559968533 : Int) * 1099511627776 = (408559968533 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P00AtanValue.lo))) = q11EdgeS004G032082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G032082P00.g.hi = N3.frac (408559968537) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (408559968537 : Int) * 1099511627776 = (408559968537 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G032082Y * q11EdgeS004G032082P00AtanValue.hi))) = q11EdgeS004G032082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G032082P00.l.lo = N3.frac (1346322579489) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1346322579489 : Int) * 2199023255552 = (1346322579489 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.lo) = q11EdgeS004G032082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G032082P00.l.hi = N3.frac (1346322579491) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1346322579491 : Int) * 2199023255552 = (1346322579491 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G032082P00LogValue.hi) = q11EdgeS004G032082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G032082P00.a.lo = N3.frac (1125421043267) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1125421043267 : Int) * 1099511627776 = (1125421043267 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G032082P00AtanValue.lo = q11EdgeS004G032082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G032082P00.a.hi = N3.frac (1125421043269) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1125421043269 : Int) * 1099511627776 = (1125421043269 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G032082P00AtanValue.hi = q11EdgeS004G032082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G032082P00_exact : edge (q11EdgeS004G032082X - pinnedEdge 0) q11EdgeS004G032082Y = q11EdgeS004G032082P00 := by
  rw [q11EdgeS004G032082P00U_exact]
  exact q11EdgeS004G032082P00AtU_exact

end Li2Lean.P0.Q11Data
end
