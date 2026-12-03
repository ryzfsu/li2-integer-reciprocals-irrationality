/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082F04U : Rat := ((86335829854273824581 : Rat) / 12501340258005845000)
def q11EdgeS000G013082F04LogArgument : Rat := ((7453963372213725053242442662249159825561 : Rat) / 156283508246437647231616054164025000000)
def q11EdgeS000G013082F04AtanArgument : Rat := ((86335829854273824581 : Rat) / 296404432500000000)
theorem q11EdgeS000G013082F04U_exact : q11EdgeS000G013082X + frequencyEdge 4 = q11EdgeS000G013082F04U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 2 + (9 : Int) * 12501340258005845000) * (12501340258005845000 : Int) = (86335829854273824581 : Int) * 12501340258005845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G013082X + frequencyEdge 4) = N3.frac (86335829854273824581) (12501340258005845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082F04U = N3.frac (86335829854273824581) (12501340258005845000) := rfl
  have hInt9 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (86335829854273824581 : Int) * 12501340258005845000 = (86335829854273824581 : Int) * 12501340258005845000 := rfl
  have hBridge12 : (q11EdgeS000G013082X + frequencyEdge 4) = q11EdgeS000G013082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082F04LogArgument_exact : q11EdgeS000G013082F04U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082F04LogArgument := by
  have hBridge1 : q11EdgeS000G013082F04U = N3.frac (86335829854273824581) (12501340258005845000) := rfl
  have hInt2 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86335829854273824581 : Int) * (86335829854273824581 : Int) * (156283508246437647231616054164025000000 : Int) = (7453875516626119406186192662249159825561 : Int) * 12501340258005845000 * 12501340258005845000 := rfl
  have hBridge6 : (q11EdgeS000G013082F04U * q11EdgeS000G013082F04U) = N3.frac (7453875516626119406186192662249159825561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04U ^ 2) = (q11EdgeS000G013082F04U * q11EdgeS000G013082F04U) := pow_two q11EdgeS000G013082F04U
  have hBridge8 : (q11EdgeS000G013082F04U ^ 2) = N3.frac (7453875516626119406186192662249159825561) (156283508246437647231616054164025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7453875516626119406186192662249159825561 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 156283508246437647231616054164025000000) * (156283508246437647231616054164025000000 : Int) = (7453963372213725053242442662249159825561 : Int) * 156283508246437647231616054164025000000 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082F04U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (7453963372213725053242442662249159825561) (156283508246437647231616054164025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082F04LogArgument = N3.frac (7453963372213725053242442662249159825561) (156283508246437647231616054164025000000) := rfl
  have hInt23 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7453963372213725053242442662249159825561 : Int) * 156283508246437647231616054164025000000 = (7453963372213725053242442662249159825561 : Int) * 156283508246437647231616054164025000000 := rfl
  have hBridge26 : ((q11EdgeS000G013082F04U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082F04AtanArgument_exact : q11EdgeS000G013082F04U / q11EdgeS000G013082Y = q11EdgeS000G013082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G013082F04U = N3.frac (86335829854273824581) (12501340258005845000) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86335829854273824581 : Int) * 2500268051601169 * (296404432500000000 : Int) = (86335829854273824581 : Int) * 12501340258005845000 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082F04U / q11EdgeS000G013082Y) = N3.frac (86335829854273824581) (296404432500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082F04AtanArgument = N3.frac (86335829854273824581) (296404432500000000) := rfl
  have hInt10 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86335829854273824581 : Int) * 296404432500000000 = (86335829854273824581 : Int) * 296404432500000000 := rfl
  have hBridge13 : (q11EdgeS000G013082F04U / q11EdgeS000G013082Y) = q11EdgeS000G013082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082F04LogK : Int := 6
def q11EdgeS000G013082F04LogDown : Rat := ((819396218281 : Rat) / 1099511627776)
def q11EdgeS000G013082F04LogUp : Rat := ((409698109141 : Rat) / 549755813888)
def q11EdgeS000G013082F04LogY : Rat := ((-280115409495 : Rat) / 1918907846057)
theorem q11EdgeS000G013082F04LogK_exact : logRed q11EdgeS000G013082F04LogArgument = q11EdgeS000G013082F04LogK := by
  have hBridge1 : q11EdgeS000G013082F04LogArgument = N3.frac (7453963372213725053242442662249159825561) (156283508246437647231616054164025000000) := rfl
  have hInt2 : (156283508246437647231616054164025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (73759405504245412774734698091872232041 : Int) * 7453963372213725053242442662249159825561 + (-3517964967346047291147381988609420466851 : Int) * 156283508246437647231616054164025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082F04LogArgument.num = (7453963372213725053242442662249159825561 : Int) ∧ q11EdgeS000G013082F04LogArgument.den = (156283508246437647231616054164025000000 : Nat) := N3.canonical hInt2 (73759405504245412774734698091872232041) (-3517964967346047291147381988609420466851) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7453963372213725053242442662249159825561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7453963372213725053242442662249159825561 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7453963372213725053242442662249159825561 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156283508246437647231616054164025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156283508246437647231616054164025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156283508246437647231616054164025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10002144527772009422823427466497600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7453963372213725053242442662249159825561 : Int) * 1 * (10002144527772009422823427466497600000000 : Int) = (7453963372213725053242442662249159825561 : Int) * 156283508246437647231616054164025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082F04LogArgument / pow2z (6 : Int)) = N3.frac (7453963372213725053242442662249159825561) (10002144527772009422823427466497600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10002144527772009422823427466497600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10002144527772009422823427466497599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7453963372213725053242442662249159825561 : Int) * 3 ≤ (4 : Int) * 10002144527772009422823427466497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17646687994446862531566381879242920523317 rfl
  have hBridge42 : (q11EdgeS000G013082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10002144527772009422823427466497600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10002144527772009422823427466497599999999 rfl
  have hInt45 : (2 : Int) * 10002144527772009422823427466497600000000 ≤ (7453963372213725053242442662249159825561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2357601061097156314080473053752279476683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 126 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G013082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7453963372213725053242442662249159825561 : Int) - (Nat.log2 156283508246437647231616054164025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS000G013082F04LogDown_exact : rdn (q11EdgeS000G013082F04LogArgument / pow2z q11EdgeS000G013082F04LogK) = q11EdgeS000G013082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G013082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F04LogArgument = N3.frac (7453963372213725053242442662249159825561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10002144527772009422823427466497600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7453963372213725053242442662249159825561 : Int) * 1 * (10002144527772009422823427466497600000000 : Int) = (7453963372213725053242442662249159825561 : Int) * 156283508246437647231616054164025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F04LogArgument / pow2z q11EdgeS000G013082F04LogK) = N3.frac (7453963372213725053242442662249159825561) (10002144527772009422823427466497600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10002144527772009422823427466497600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819396218281 : Int) * 10002144527772009422823427466497600000000 ≤ (7453963372213725053242442662249159825561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9011902233296402681082440928333722382336 rfl
  have hInt18 : (7453963372213725053242442662249159825561 : Int) * 1099511627776 < ((819396218281 : Int)+1) * 10002144527772009422823427466497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990242294475606741740986538163877617663 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082F04LogArgument / pow2z q11EdgeS000G013082F04LogK)) = N3.frac (819396218281) 1099511627776 := root129_rdn_cert (819396218281 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082F04LogDown = N3.frac (819396218281) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819396218281 : Int) * 1099511627776 = (819396218281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082F04LogArgument / pow2z q11EdgeS000G013082F04LogK)) = q11EdgeS000G013082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082F04LogUp_exact : rup (q11EdgeS000G013082F04LogArgument / pow2z q11EdgeS000G013082F04LogK) = q11EdgeS000G013082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G013082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G013082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F04LogArgument = N3.frac (7453963372213725053242442662249159825561) (156283508246437647231616054164025000000) := rfl
  have hInt10 : (156283508246437647231616054164025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10002144527772009422823427466497600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7453963372213725053242442662249159825561 : Int) * 1 * (10002144527772009422823427466497600000000 : Int) = (7453963372213725053242442662249159825561 : Int) * 156283508246437647231616054164025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F04LogArgument / pow2z q11EdgeS000G013082F04LogK) = N3.frac (7453963372213725053242442662249159825561) (10002144527772009422823427466497600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10002144527772009422823427466497600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819396218282 : Int)-1) * 10002144527772009422823427466497600000000 < (7453963372213725053242442662249159825561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9011902233296402681082440928333722382335 rfl
  have hInt18 : (7453963372213725053242442662249159825561 : Int) * 1099511627776 ≤ (819396218282 : Int) * 10002144527772009422823427466497600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 990242294475606741740986538163877617664 rfl
  have hBridge19 : (rup (q11EdgeS000G013082F04LogArgument / pow2z q11EdgeS000G013082F04LogK)) = N3.frac (819396218282) 1099511627776 := root129_rup_cert (819396218282 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082F04LogUp = N3.frac (409698109141) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819396218282 : Int) * 549755813888 = (409698109141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082F04LogArgument / pow2z q11EdgeS000G013082F04LogK)) = q11EdgeS000G013082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082F04LogY_exact : logCoordinate q11EdgeS000G013082F04LogDown = q11EdgeS000G013082F04LogY := by
  have hBridge1 : q11EdgeS000G013082F04LogDown = N3.frac (819396218281) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819396218281 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280115409495 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082F04LogDown - (1 : Rat)) = N3.frac (-280115409495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819396218281 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918907846057 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082F04LogDown + (1 : Rat)) = N3.frac (1918907846057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280115409495 : Int) * 1099511627776 * (1918907846057 : Int) = (-280115409495 : Int) * 1099511627776 * (1918907846057 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082F04LogDown - (1 : Rat)) / (q11EdgeS000G013082F04LogDown + (1 : Rat))) = N3.frac (-280115409495) (1918907846057) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082F04LogDown = ((q11EdgeS000G013082F04LogDown - (1 : Rat)) / (q11EdgeS000G013082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082F04LogDown = N3.frac (-280115409495) (1918907846057) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt23 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280115409495 : Int) * 1918907846057 = (-280115409495 : Int) * 1918907846057 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082F04LogDown = q11EdgeS000G013082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082F04LogH0 : Rat := ((52498341892727143690561269749501845269873171231561973642820654417151860995926414992015457170077456846487125775653055940301148 : Rat) / 52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173)
def q11EdgeS000G013082F04LogH1 : Rat := ((14339235191610035844379623822957926473338848154199022862209398170337405543354592264179353489967626797 : Rat) / 42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231)
def q11EdgeS000G013082F04LogH2 : Rat := ((3903783557063851190762619263907204153459637378961823936918694264807269566048 : Rat) / 19221418793158351472486329074322313648358771767111731205659742577408035010865)
def q11EdgeS000G013082F04LogH3 : Rat := ((151660152733465298383412497343494981728081197132311 : Rat) / 1044016108495359595597313986894434008973225098436077)
def q11EdgeS000G013082F04LogH4 : Rat := ((41210462321979231140314964 : Rat) / 364538524844252405834277651)
def q11EdgeS000G013082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082F04LogP1 : Rat := ((78464642636551536155025 : Rat) / 3682207321659115210447249)
def q11EdgeS000G013082F04LogP2 : Rat := ((6156700144081741203106044433422099760832750625 : Rat) / 13558650759679994748017064764862779337314611668001)
def q11EdgeS000G013082F04LogP3 : Rat := ((483083276625779176599461176732470377612629277060482314871807165640625 : Rat) / 49925763099112601227237218374863152333399407187303197936778552149111779249)
def q11EdgeS000G013082F04LogP4 : Rat := ((37904956664136132889874115645325703628732719770039956784565061253812106528598173603437890625 : Rat) / 183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001)
def q11EdgeS000G013082F04LogP5 : Rat := ((2974198878805414298913905320184271470553056413509711242917159811927393207607699340694621205784757270816708994140625 : Rat) / 676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249)
def q11EdgeS000G013082F04LogP6 : Rat := ((233369452155499085760100068046973149978757093374936970435615393399400422501255771833931516992241334083173097395750318874840155566650390625 : Rat) / 2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001)
theorem q11EdgeS000G013082F04LogH6_exact : hsum (q11EdgeS000G013082F04LogY ^ 2) 6 0 = q11EdgeS000G013082F04LogH6 := by
  have hBridge1 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt2 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge6 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge8 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082F04LogH5_exact : hsum (q11EdgeS000G013082F04LogY ^ 2) 5 1 = q11EdgeS000G013082F04LogH5 := by
  have hBridge1 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt2 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge6 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge8 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78464642636551536155025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3682207321659115210447249 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH6)) = q11EdgeS000G013082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 5 0 q11EdgeS000G013082F04LogH6 q11EdgeS000G013082F04LogH5 q11EdgeS000G013082F04LogH6_exact hBridge32
theorem q11EdgeS000G013082F04LogH4_exact : hsum (q11EdgeS000G013082F04LogY ^ 2) 4 2 = q11EdgeS000G013082F04LogH4 := by
  have hBridge1 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt2 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge6 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge8 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F04LogH4 = N3.frac (41210462321979231140314964) (364538524844252405834277651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40504280538250267314919739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78464642636551536155025 : Int) * (1 : Int) * (40504280538250267314919739 : Int) = (78464642636551536155025 : Int) * 3682207321659115210447249 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH5) = N3.frac (78464642636551536155025) (40504280538250267314919739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40504280538250267314919739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364538524844252405834277651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40504280538250267314919739 + (78464642636551536155025 : Int) * 9) * (364538524844252405834277651 : Int) = (41210462321979231140314964 : Int) * 9 * 40504280538250267314919739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH5)) = N3.frac (41210462321979231140314964) (364538524844252405834277651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364538524844252405834277651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364538524844252405834277651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41210462321979231140314964 : Int) * 364538524844252405834277651 = (41210462321979231140314964 : Int) * 364538524844252405834277651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH5)) = q11EdgeS000G013082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 4 1 q11EdgeS000G013082F04LogH5 q11EdgeS000G013082F04LogH4 q11EdgeS000G013082F04LogH5_exact hBridge32
theorem q11EdgeS000G013082F04LogH3_exact : hsum (q11EdgeS000G013082F04LogY ^ 2) 3 3 = q11EdgeS000G013082F04LogH3 := by
  have hBridge1 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt2 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge6 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge8 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F04LogH3 = N3.frac (151660152733465298383412497343494981728081197132311) (1044016108495359595597313986894434008973225098436077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F04LogH4 = N3.frac (41210462321979231140314964) (364538524844252405834277651) := rfl
  have hInt19 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364538524844252405834277651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149145158356479942228187712413490572710460728348011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78464642636551536155025 : Int) * (41210462321979231140314964 : Int) * (149145158356479942228187712413490572710460728348011 : Int) = (359284910997908022174969275714915573945781254900 : Int) * 3682207321659115210447249 * 364538524844252405834277651 := rfl
  have hBridge23 : ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH4) = N3.frac (359284910997908022174969275714915573945781254900) (149145158356479942228187712413490572710460728348011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149145158356479942228187712413490572710460728348011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1044016108495359595597313986894434008973225098436077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149145158356479942228187712413490572710460728348011 + (359284910997908022174969275714915573945781254900 : Int) * 7) * (1044016108495359595597313986894434008973225098436077 : Int) = (151660152733465298383412497343494981728081197132311 : Int) * 7 * 149145158356479942228187712413490572710460728348011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH4)) = N3.frac (151660152733465298383412497343494981728081197132311) (1044016108495359595597313986894434008973225098436077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1044016108495359595597313986894434008973225098436077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1044016108495359595597313986894434008973225098436077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151660152733465298383412497343494981728081197132311 : Int) * 1044016108495359595597313986894434008973225098436077 = (151660152733465298383412497343494981728081197132311 : Int) * 1044016108495359595597313986894434008973225098436077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH4)) = q11EdgeS000G013082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 3 2 q11EdgeS000G013082F04LogH4 q11EdgeS000G013082F04LogH3 q11EdgeS000G013082F04LogH4_exact hBridge32
theorem q11EdgeS000G013082F04LogH2_exact : hsum (q11EdgeS000G013082F04LogY ^ 2) 2 4 = q11EdgeS000G013082F04LogH2 := by
  have hBridge1 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt2 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge6 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge8 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F04LogH2 = N3.frac (3903783557063851190762619263907204153459637378961823936918694264807269566048) (19221418793158351472486329074322313648358771767111731205659742577408035010865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F04LogH3 = N3.frac (151660152733465298383412497343494981728081197132311) (1044016108495359595597313986894434008973225098436077) := rfl
  have hInt19 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1044016108495359595597313986894434008973225098436077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3844283758631670294497265814864462729671754353422346241131948515481607002173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78464642636551536155025 : Int) * (151660152733465298383412497343494981728081197132311 : Int) * (3844283758631670294497265814864462729671754353422346241131948515481607002173 : Int) = (11899959686436179253070689808548284757576605107895539157349149865132512775 : Int) * 3682207321659115210447249 * 1044016108495359595597313986894434008973225098436077 := rfl
  have hBridge23 : ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH3) = N3.frac (11899959686436179253070689808548284757576605107895539157349149865132512775) (3844283758631670294497265814864462729671754353422346241131948515481607002173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3844283758631670294497265814864462729671754353422346241131948515481607002173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19221418793158351472486329074322313648358771767111731205659742577408035010865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3844283758631670294497265814864462729671754353422346241131948515481607002173 + (11899959686436179253070689808548284757576605107895539157349149865132512775 : Int) * 5) * (19221418793158351472486329074322313648358771767111731205659742577408035010865 : Int) = (3903783557063851190762619263907204153459637378961823936918694264807269566048 : Int) * 5 * 3844283758631670294497265814864462729671754353422346241131948515481607002173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH3)) = N3.frac (3903783557063851190762619263907204153459637378961823936918694264807269566048) (19221418793158351472486329074322313648358771767111731205659742577408035010865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19221418793158351472486329074322313648358771767111731205659742577408035010865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19221418793158351472486329074322313648358771767111731205659742577408035010865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3903783557063851190762619263907204153459637378961823936918694264807269566048 : Int) * 19221418793158351472486329074322313648358771767111731205659742577408035010865 = (3903783557063851190762619263907204153459637378961823936918694264807269566048 : Int) * 19221418793158351472486329074322313648358771767111731205659742577408035010865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH3)) = q11EdgeS000G013082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 2 3 q11EdgeS000G013082F04LogH3 q11EdgeS000G013082F04LogH2 q11EdgeS000G013082F04LogH3_exact hBridge32
theorem q11EdgeS000G013082F04LogH1_exact : hsum (q11EdgeS000G013082F04LogY ^ 2) 1 5 = q11EdgeS000G013082F04LogH1 := by
  have hBridge1 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt2 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge6 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge8 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F04LogH1 = N3.frac (14339235191610035844379623822957926473338848154199022862209398170337405543354592264179353489967626797) (42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F04LogH2 = N3.frac (3903783557063851190762619263907204153459637378961823936918694264807269566048) (19221418793158351472486329074322313648358771767111731205659742577408035010865) := rfl
  have hInt19 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19221418793158351472486329074322313648358771767111731205659742577408035010865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14155449802568759199445512943549538395462796919122472427200238574931640961737154000508360601444872077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78464642636551536155025 : Int) * (3903783557063851190762619263907204153459637378961823936918694264807269566048 : Int) * (14155449802568759199445512943549538395462796919122472427200238574931640961737154000508360601444872077 : Int) = (61261796347092214978036959802796025958683745025516811669719865135254860539146087890330962840918240 : Int) * 3682207321659115210447249 * 19221418793158351472486329074322313648358771767111731205659742577408035010865 := rfl
  have hBridge23 : ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH2) = N3.frac (61261796347092214978036959802796025958683745025516811669719865135254860539146087890330962840918240) (14155449802568759199445512943549538395462796919122472427200238574931640961737154000508360601444872077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14155449802568759199445512943549538395462796919122472427200238574931640961737154000508360601444872077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14155449802568759199445512943549538395462796919122472427200238574931640961737154000508360601444872077 + (61261796347092214978036959802796025958683745025516811669719865135254860539146087890330962840918240 : Int) * 3) * (42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231 : Int) = (14339235191610035844379623822957926473338848154199022862209398170337405543354592264179353489967626797 : Int) * 3 * 14155449802568759199445512943549538395462796919122472427200238574931640961737154000508360601444872077 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH2)) = N3.frac (14339235191610035844379623822957926473338848154199022862209398170337405543354592264179353489967626797) (42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14339235191610035844379623822957926473338848154199022862209398170337405543354592264179353489967626797 : Int) * 42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231 = (14339235191610035844379623822957926473338848154199022862209398170337405543354592264179353489967626797 : Int) * 42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH2)) = q11EdgeS000G013082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 1 4 q11EdgeS000G013082F04LogH2 q11EdgeS000G013082F04LogH1 q11EdgeS000G013082F04LogH2_exact hBridge32
theorem q11EdgeS000G013082F04LogH0_exact : hsum (q11EdgeS000G013082F04LogY ^ 2) 0 6 = q11EdgeS000G013082F04LogH0 := by
  have hBridge1 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt2 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge6 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge8 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082F04LogH0 = N3.frac (52498341892727143690561269749501845269873171231561973642820654417151860995926414992015457170077456846487125775653055940301148) (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082F04LogH1 = N3.frac (14339235191610035844379623822957926473338848154199022862209398170337405543354592264179353489967626797) (42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231) := rfl
  have hInt19 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78464642636551536155025 : Int) * (14339235191610035844379623822957926473338848154199022862209398170337405543354592264179353489967626797 : Int) * (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 : Int) = (375040988330381684881325820232439133391288869414848839396194514738063941115336883099546329385797112498823125562447178734975 : Int) * 3682207321659115210447249 * 42466349407706277598336538830648615186388390757367417281600715724794922885211462001525081804334616231 := rfl
  have hBridge23 : ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH1) = N3.frac (375040988330381684881325820232439133391288869414848839396194514738063941115336883099546329385797112498823125562447178734975) (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 + (375040988330381684881325820232439133391288869414848839396194514738063941115336883099546329385797112498823125562447178734975 : Int) * 1) * (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 : Int) = (52498341892727143690561269749501845269873171231561973642820654417151860995926414992015457170077456846487125775653055940301148 : Int) * 1 * 52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH1)) = N3.frac (52498341892727143690561269749501845269873171231561973642820654417151860995926414992015457170077456846487125775653055940301148) (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52498341892727143690561269749501845269873171231561973642820654417151860995926414992015457170077456846487125775653055940301148 : Int) * 52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 = (52498341892727143690561269749501845269873171231561973642820654417151860995926414992015457170077456846487125775653055940301148 : Int) * 52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082F04LogY ^ 2) * q11EdgeS000G013082F04LogH1)) = q11EdgeS000G013082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 0 5 q11EdgeS000G013082F04LogH1 q11EdgeS000G013082F04LogH0 q11EdgeS000G013082F04LogH1_exact hBridge32
theorem q11EdgeS000G013082F04LogP0_exact : (q11EdgeS000G013082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082F04LogP0 := by
  have hBridge1 : q11EdgeS000G013082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082F04LogP1_exact : (q11EdgeS000G013082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082F04LogP1 := by
  have hBridge1 : q11EdgeS000G013082F04LogP1 = N3.frac (78464642636551536155025) (3682207321659115210447249) := rfl
  have hBridge2 : q11EdgeS000G013082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt4 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge8 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge10 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78464642636551536155025 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1 * 3682207321659115210447249 := rfl
  have hBridge15 : (q11EdgeS000G013082F04LogP0 * (q11EdgeS000G013082F04LogY ^ 2)) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78464642636551536155025 : Int) * 3682207321659115210447249 = (78464642636551536155025 : Int) * 3682207321659115210447249 := rfl
  have hBridge19 : (q11EdgeS000G013082F04LogP0 * (q11EdgeS000G013082F04LogY ^ 2)) = q11EdgeS000G013082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 0 q11EdgeS000G013082F04LogP0 q11EdgeS000G013082F04LogP1 q11EdgeS000G013082F04LogP0_exact hBridge19
theorem q11EdgeS000G013082F04LogP2_exact : (q11EdgeS000G013082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082F04LogP2 := by
  have hBridge1 : q11EdgeS000G013082F04LogP2 = N3.frac (6156700144081741203106044433422099760832750625) (13558650759679994748017064764862779337314611668001) := rfl
  have hBridge2 : q11EdgeS000G013082F04LogP1 = N3.frac (78464642636551536155025) (3682207321659115210447249) := rfl
  have hBridge3 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt4 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge8 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge10 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge9.trans hBridge8
  have hInt11 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13558650759679994748017064764862779337314611668001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78464642636551536155025 : Int) * (78464642636551536155025 : Int) * (13558650759679994748017064764862779337314611668001 : Int) = (6156700144081741203106044433422099760832750625 : Int) * 3682207321659115210447249 * 3682207321659115210447249 := rfl
  have hBridge15 : (q11EdgeS000G013082F04LogP1 * (q11EdgeS000G013082F04LogY ^ 2)) = N3.frac (6156700144081741203106044433422099760832750625) (13558650759679994748017064764862779337314611668001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13558650759679994748017064764862779337314611668001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13558650759679994748017064764862779337314611668001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6156700144081741203106044433422099760832750625 : Int) * 13558650759679994748017064764862779337314611668001 = (6156700144081741203106044433422099760832750625 : Int) * 13558650759679994748017064764862779337314611668001 := rfl
  have hBridge19 : (q11EdgeS000G013082F04LogP1 * (q11EdgeS000G013082F04LogY ^ 2)) = q11EdgeS000G013082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 1 q11EdgeS000G013082F04LogP1 q11EdgeS000G013082F04LogP2 q11EdgeS000G013082F04LogP1_exact hBridge19
theorem q11EdgeS000G013082F04LogP3_exact : (q11EdgeS000G013082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082F04LogP3 := by
  have hBridge1 : q11EdgeS000G013082F04LogP3 = N3.frac (483083276625779176599461176732470377612629277060482314871807165640625) (49925763099112601227237218374863152333399407187303197936778552149111779249) := rfl
  have hBridge2 : q11EdgeS000G013082F04LogP2 = N3.frac (6156700144081741203106044433422099760832750625) (13558650759679994748017064764862779337314611668001) := rfl
  have hBridge3 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt4 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge8 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge10 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge9.trans hBridge8
  have hInt11 : (13558650759679994748017064764862779337314611668001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49925763099112601227237218374863152333399407187303197936778552149111779249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6156700144081741203106044433422099760832750625 : Int) * (78464642636551536155025 : Int) * (49925763099112601227237218374863152333399407187303197936778552149111779249 : Int) = (483083276625779176599461176732470377612629277060482314871807165640625 : Int) * 13558650759679994748017064764862779337314611668001 * 3682207321659115210447249 := rfl
  have hBridge15 : (q11EdgeS000G013082F04LogP2 * (q11EdgeS000G013082F04LogY ^ 2)) = N3.frac (483083276625779176599461176732470377612629277060482314871807165640625) (49925763099112601227237218374863152333399407187303197936778552149111779249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49925763099112601227237218374863152333399407187303197936778552149111779249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49925763099112601227237218374863152333399407187303197936778552149111779249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (483083276625779176599461176732470377612629277060482314871807165640625 : Int) * 49925763099112601227237218374863152333399407187303197936778552149111779249 = (483083276625779176599461176732470377612629277060482314871807165640625 : Int) * 49925763099112601227237218374863152333399407187303197936778552149111779249 := rfl
  have hBridge19 : (q11EdgeS000G013082F04LogP2 * (q11EdgeS000G013082F04LogY ^ 2)) = q11EdgeS000G013082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 2 q11EdgeS000G013082F04LogP2 q11EdgeS000G013082F04LogP3 q11EdgeS000G013082F04LogP2_exact hBridge19
theorem q11EdgeS000G013082F04LogP4_exact : (q11EdgeS000G013082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082F04LogP4 := by
  have hBridge1 : q11EdgeS000G013082F04LogP4 = N3.frac (37904956664136132889874115645325703628732719770039956784565061253812106528598173603437890625) (183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001) := rfl
  have hBridge2 : q11EdgeS000G013082F04LogP3 = N3.frac (483083276625779176599461176732470377612629277060482314871807165640625) (49925763099112601227237218374863152333399407187303197936778552149111779249) := rfl
  have hBridge3 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt4 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge8 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge10 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge9.trans hBridge8
  have hInt11 : (49925763099112601227237218374863152333399407187303197936778552149111779249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (483083276625779176599461176732470377612629277060482314871807165640625 : Int) * (78464642636551536155025 : Int) * (183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001 : Int) = (37904956664136132889874115645325703628732719770039956784565061253812106528598173603437890625 : Int) * 49925763099112601227237218374863152333399407187303197936778552149111779249 * 3682207321659115210447249 := rfl
  have hBridge15 : (q11EdgeS000G013082F04LogP3 * (q11EdgeS000G013082F04LogY ^ 2)) = N3.frac (37904956664136132889874115645325703628732719770039956784565061253812106528598173603437890625) (183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37904956664136132889874115645325703628732719770039956784565061253812106528598173603437890625 : Int) * 183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001 = (37904956664136132889874115645325703628732719770039956784565061253812106528598173603437890625 : Int) * 183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001 := rfl
  have hBridge19 : (q11EdgeS000G013082F04LogP3 * (q11EdgeS000G013082F04LogY ^ 2)) = q11EdgeS000G013082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 3 q11EdgeS000G013082F04LogP3 q11EdgeS000G013082F04LogP4 q11EdgeS000G013082F04LogP3_exact hBridge19
theorem q11EdgeS000G013082F04LogP5_exact : (q11EdgeS000G013082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082F04LogP5 := by
  have hBridge1 : q11EdgeS000G013082F04LogP5 = N3.frac (2974198878805414298913905320184271470553056413509711242917159811927393207607699340694621205784757270816708994140625) (676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249) := rfl
  have hBridge2 : q11EdgeS000G013082F04LogP4 = N3.frac (37904956664136132889874115645325703628732719770039956784565061253812106528598173603437890625) (183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001) := rfl
  have hBridge3 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt4 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge8 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge10 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge9.trans hBridge8
  have hInt11 : (183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37904956664136132889874115645325703628732719770039956784565061253812106528598173603437890625 : Int) * (78464642636551536155025 : Int) * (676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249 : Int) = (2974198878805414298913905320184271470553056413509711242917159811927393207607699340694621205784757270816708994140625 : Int) * 183837010422970898694097570695448550590425934014577563989613487986125207295287714292316371447336001 * 3682207321659115210447249 := rfl
  have hBridge15 : (q11EdgeS000G013082F04LogP4 * (q11EdgeS000G013082F04LogY ^ 2)) = N3.frac (2974198878805414298913905320184271470553056413509711242917159811927393207607699340694621205784757270816708994140625) (676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2974198878805414298913905320184271470553056413509711242917159811927393207607699340694621205784757270816708994140625 : Int) * 676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249 = (2974198878805414298913905320184271470553056413509711242917159811927393207607699340694621205784757270816708994140625 : Int) * 676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249 := rfl
  have hBridge19 : (q11EdgeS000G013082F04LogP4 * (q11EdgeS000G013082F04LogY ^ 2)) = q11EdgeS000G013082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 4 q11EdgeS000G013082F04LogP4 q11EdgeS000G013082F04LogP5 q11EdgeS000G013082F04LogP4_exact hBridge19
theorem q11EdgeS000G013082F04LogP6_exact : (q11EdgeS000G013082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082F04LogP6 := by
  have hBridge1 : q11EdgeS000G013082F04LogP6 = N3.frac (233369452155499085760100068046973149978757093374936970435615393399400422501255771833931516992241334083173097395750318874840155566650390625) (2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001) := rfl
  have hBridge2 : q11EdgeS000G013082F04LogP5 = N3.frac (2974198878805414298913905320184271470553056413509711242917159811927393207607699340694621205784757270816708994140625) (676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249) := rfl
  have hBridge3 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hInt4 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge8 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge10 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge9.trans hBridge8
  have hInt11 : (676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2974198878805414298913905320184271470553056413509711242917159811927393207607699340694621205784757270816708994140625 : Int) * (78464642636551536155025 : Int) * (2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001 : Int) = (233369452155499085760100068046973149978757093374936970435615393399400422501255771833931516992241334083173097395750318874840155566650390625 : Int) * 676925985771386519554284986094407871902362108599313309135382596135244117594949066349557283645346230311536398053124789111249 * 3682207321659115210447249 := rfl
  have hBridge15 : (q11EdgeS000G013082F04LogP5 * (q11EdgeS000G013082F04LogY ^ 2)) = N3.frac (233369452155499085760100068046973149978757093374936970435615393399400422501255771833931516992241334083173097395750318874840155566650390625) (2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (233369452155499085760100068046973149978757093374936970435615393399400422501255771833931516992241334083173097395750318874840155566650390625 : Int) * 2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001 = (233369452155499085760100068046973149978757093374936970435615393399400422501255771833931516992241334083173097395750318874840155566650390625 : Int) * 2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001 := rfl
  have hBridge19 : (q11EdgeS000G013082F04LogP5 * (q11EdgeS000G013082F04LogY ^ 2)) = q11EdgeS000G013082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04LogY ^ 2) 5 q11EdgeS000G013082F04LogP5 q11EdgeS000G013082F04LogP6 q11EdgeS000G013082F04LogP5_exact hBridge19
def q11EdgeS000G013082F04LogPositive : QI := ⟨((4249424917177 : Rat) / 1099511627776), ((4249424917241 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082F04LogPositive_exact : logPos q11EdgeS000G013082F04LogArgument q11EdgeS000G013082F04LogK = q11EdgeS000G013082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082F04LogArgument q11EdgeS000G013082F04LogK q11EdgeS000G013082F04LogDown q11EdgeS000G013082F04LogUp q11EdgeS000G013082F04LogY q11EdgeS000G013082F04LogH0 q11EdgeS000G013082F04LogP6 q11EdgeS000G013082F04LogPositive
    q11EdgeS000G013082F04LogDown_exact q11EdgeS000G013082F04LogUp_exact q11EdgeS000G013082F04LogY_exact q11EdgeS000G013082F04LogH0_exact q11EdgeS000G013082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F04LogDown = N3.frac (819396218281) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G013082F04LogUp = N3.frac (409698109141) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G013082F04LogY = N3.frac (-280115409495) (1918907846057) := rfl
  have hBridge7 : q11EdgeS000G013082F04LogH0 = N3.frac (52498341892727143690561269749501845269873171231561973642820654417151860995926414992015457170077456846487125775653055940301148) (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173) := rfl
  have hBridge8 : q11EdgeS000G013082F04LogP6 = N3.frac (233369452155499085760100068046973149978757093374936970435615393399400422501255771833931516992241334083173097395750318874840155566650390625) (2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819396218281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819396218280 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918907846057 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918907846056 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280115409495 : Int) * 1 < (0 : Int) * 1918907846057 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280115409494 rfl
  have hBridge16 : q11EdgeS000G013082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G013082F04LogY) = N3.frac (280115409495) (1918907846057) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280115409495) (1918907846057))
  have hInt18 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280115409495 : Int) * (52498341892727143690561269749501845269873171231561973642820654417151860995926414992015457170077456846487125775653055940301148 : Int) * (100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861 : Int) = (-14705594537089777217183275642268865460028652146243235715429104478904374094475246262375716940565880685421932588892625265765598345638600260 : Int) * 1918907846057 * 52123300904396762005679943929269406136481882362147124803424459902413797054811078108915910840691659733988302650090608761566173 := rfl
  have hBridge22 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0) = N3.frac (-14705594537089777217183275642268865460028652146243235715429104478904374094475246262375716940565880685421932588892625265765598345638600260) (100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14705594537089777217183275642268865460028652146243235715429104478904374094475246262375716940565880685421932588892625265765598345638600260 : Int) * (100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861 : Int) = (-29411189074179554434366551284537730920057304292486471430858208957808748188950492524751433881131761370843865177785250531531196691277200520 : Int) * 1 * 100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0)) = N3.frac (-29411189074179554434366551284537730920057304292486471430858208957808748188950492524751433881131761370843865177785250531531196691277200520) (100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4783034813311043267577093510362852683701600189627020062255276483980717050257988473713659928977020935429540133547760357576948354642219862859162946035215191074057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280115409495 : Int) * (233369452155499085760100068046973149978757093374936970435615393399400422501255771833931516992241334083173097395750318874840155566650390625 : Int) * (4783034813311043267577093510362852683701600189627020062255276483980717050257988473713659928977020935429540133547760357576948354642219862859162946035215191074057 : Int) = (65370379654161436823788553893155248801569593761856421043387114454398569436415272678994014018068232034573132565978118644402677829221777935423583984375 : Int) * 1918907846057 * 2492581821028713488192416740754670367572505083537704849476980723940679092409823710443205920104283214225596527336780379978055430278057606802507004001 := rfl
  have hBridge32 : ((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) = N3.frac (65370379654161436823788553893155248801569593761856421043387114454398569436415272678994014018068232034573132565978118644402677829221777935423583984375) (4783034813311043267577093510362852683701600189627020062255276483980717050257988473713659928977020935429540133547760357576948354642219862859162946035215191074057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918907846057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280115409495 : Int) * (-280115409495 : Int) * (3682207321659115210447249 : Int) = (78464642636551536155025 : Int) * 1918907846057 * 1918907846057 := rfl
  have hBridge37 : (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) = N3.frac (78464642636551536155025) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G013082F04LogY ^ 2) = (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogY) := pow_two q11EdgeS000G013082F04LogY
  have hBridge39 : (q11EdgeS000G013082F04LogY ^ 2) = N3.frac (78464642636551536155025) (3682207321659115210447249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3682207321659115210447249 - (78464642636551536155025 : Int) * 1) * (3682207321659115210447249 : Int) = (3603742679022563674292224 : Int) * 1 * 3682207321659115210447249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2)) = N3.frac (3603742679022563674292224) (3682207321659115210447249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4783034813311043267577093510362852683701600189627020062255276483980717050257988473713659928977020935429540133547760357576948354642219862859162946035215191074057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3682207321659115210447249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4681112492116066356512135213993889665915761840776666362331915518540207714850480379919418986997118091624033574263257417800963895279197463068433381334256013279232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3603742679022563674292224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (65370379654161436823788553893155248801569593761856421043387114454398569436415272678994014018068232034573132565978118644402677829221777935423583984375 : Int) * 3682207321659115210447249 * (4681112492116066356512135213993889665915761840776666362331915518540207714850480379919418986997118091624033574263257417800963895279197463068433381334256013279232 : Int) = (65370379654161436823788553893155248801569593761856421043387114454398569436415272678994014018068232034573132565978118644402677829221777935423583984375 : Int) * 4783034813311043267577093510362852683701600189627020062255276483980717050257988473713659928977020935429540133547760357576948354642219862859162946035215191074057 * (3603742679022563674292224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2))) = N3.frac (65370379654161436823788553893155248801569593761856421043387114454398569436415272678994014018068232034573132565978118644402677829221777935423583984375) (4681112492116066356512135213993889665915761840776666362331915518540207714850480379919418986997118091624033574263257417800963895279197463068433381334256013279232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4681112492116066356512135213993889665915761840776666362331915518540207714850480379919418986997118091624033574263257417800963895279197463068433381334256013279232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2340556246058033178256067606996944832957880920388333181165957759270103857425240189959709493498559045812016787131628708900481947639598731534216690667128006639616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (65370379654161436823788553893155248801569593761856421043387114454398569436415272678994014018068232034573132565978118644402677829221777935423583984375 : Int) * (2340556246058033178256067606996944832957880920388333181165957759270103857425240189959709493498559045812016787131628708900481947639598731534216690667128006639616 : Int) = (65370379654161436823788553893155248801569593761856421043387114454398569436415272678994014018068232034573132565978118644402677829221777935423583984375 : Int) * 1 * 4681112492116066356512135213993889665915761840776666362331915518540207714850480379919418986997118091624033574263257417800963895279197463068433381334256013279232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2)))) = N3.frac (65370379654161436823788553893155248801569593761856421043387114454398569436415272678994014018068232034573132565978118644402677829221777935423583984375) (2340556246058033178256067606996944832957880920388333181165957759270103857425240189959709493498559045812016787131628708900481947639598731534216690667128006639616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G013082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G013082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G013082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G013082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409698109141 : Int) * 1099511627776 - (819396218281 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G013082F04LogUp - q11EdgeS000G013082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819396218281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819396218281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819396218281 : Int) = (1 : Int) * 1099511627776 * (819396218281 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G013082F04LogUp - q11EdgeS000G013082F04LogDown) / q11EdgeS000G013082F04LogDown) = N3.frac (1) (819396218281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2340556246058033178256067606996944832957880920388333181165957759270103857425240189959709493498559045812016787131628708900481947639598731534216690667128006639616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29411189074179554434366551284537730920057304292486471430858208957808748188950492524751433881131761370843865177785250531531196691277200520 : Int) * 2340556246058033178256067606996944832957880920388333181165957759270103857425240189959709493498559045812016787131628708900481947639598731534216690667128006639616 - (65370379654161436823788553893155248801569593761856421043387114454398569436415272678994014018068232034573132565978118644402677829221777935423583984375 : Int) * 100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861) * (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 : Int) = (-52995178658745010090944055532364839188345637301858880260290552569890438294310605712847715541341008223007732874464127182976007550126080306781588350066465529175115 : Int) * 100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861 * 2340556246058033178256067606996944832957880920388333181165957759270103857425240189959709493498559045812016787131628708900481947639598731534216690667128006639616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2))))) = N3.frac (-52995178658745010090944055532364839188345637301858880260290552569890438294310605712847715541341008223007732874464127182976007550126080306781588350066465529175115) (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G013082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52995178658745010090944055532364839188345637301858880260290552569890438294310605712847715541341008223007732874464127182976007550126080306781588350066465529175115 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432) * (85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000 : Int) = (332131626224380979986125650079525899212629670620104865547588847503746674596381781998146909889265066853558113291078921124043531188617705982889725544459548570824122917312693465657 : Int) * 180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2))))) + ((q11EdgeS000G013082F04LogK : Rat) * L2.lo)) = N3.frac (332131626224380979986125650079525899212629670620104865547588847503746674596381781998146909889265066853558113291078921124043531188617705982889725544459548570824122917312693465657) (85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2340556246058033178256067606996944832957880920388333181165957759270103857425240189959709493498559045812016787131628708900481947639598731534216690667128006639616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29411189074179554434366551284537730920057304292486471430858208957808748188950492524751433881131761370843865177785250531531196691277200520 : Int) * 2340556246058033178256067606996944832957880920388333181165957759270103857425240189959709493498559045812016787131628708900481947639598731534216690667128006639616 + (65370379654161436823788553893155248801569593761856421043387114454398569436415272678994014018068232034573132565978118644402677829221777935423583984375 : Int) * 100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861) * (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 : Int) = (-52995178648677971624203194261501401888799728986417162820964663729208822668333226019639763548775930064225225141139864767815377278888067921081434548011233595581365 : Int) * 100019811067836870661244556405038889287023987051352598486274789888849423721566256263041815318647888848231851432318795014540837317302629861 * 2340556246058033178256067606996944832957880920388333181165957759270103857425240189959709493498559045812016787131628708900481947639598731534216690667128006639616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2))))) = N3.frac (-52995178648677971624203194261501401888799728986417162820964663729208822668333226019639763548775930064225225141139864767815377278888067921081434548011233595581365) (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819396218281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52995178648677971624203194261501401888799728986417162820964663729208822668333226019639763548775930064225225141139864767815377278888067921081434548011233595581365 : Int) * 819396218281 + (1 : Int) * 180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432) * (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 : Int) = (-52995178648458025733649103664661451929417882274560045236809483245080479972682983587664045824335907141844904116350054126239779208086874581825487708875086126343093 : Int) * 180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 * 819396218281 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2))))) + ((q11EdgeS000G013082F04LogUp - q11EdgeS000G013082F04LogDown) / q11EdgeS000G013082F04LogDown)) = N3.frac (-52995178648458025733649103664661451929417882274560045236809483245080479972682983587664045824335907141844904116350054126239779208086874581825487708875086126343093) (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G013082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52995178648458025733649103664661451929417882274560045236809483245080479972682983587664045824335907141844904116350054126239779208086874581825487708875086126343093 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432) * (85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000 : Int) = (332131626229286196374053796848754929148124121314060965790350273623565060794104357476684687646497524037836703752862524475589523132784851801823271277434971438027277534187489922503 : Int) * 180222830946468554725717205738764752137756830869901654949778747463797997021743494626897630999389046527525292609135410585337109968249102328134685181368856511250432 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2))))) + ((q11EdgeS000G013082F04LogUp - q11EdgeS000G013082F04LogDown) / q11EdgeS000G013082F04LogDown)) + ((q11EdgeS000G013082F04LogK : Rat) * L2.hi)) = N3.frac (332131626229286196374053796848754929148124121314060965790350273623565060794104357476684687646497524037836703752862524475589523132784851801823271277434971438027277534187489922503) (85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249424917177 : Int) * 85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000 ≤ (332131626224380979986125650079525899212629670620104865547588847503746674596381781998146909889265066853558113291078921124043531188617705982889725544459548570824122917312693465657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77656345217623066877798136076678982040493369084555702376209983484720274784527250797739803881345187472066150569220344729070355203814420480344907433554489789985444011446823288832 rfl
  have hInt115 : (332131626224380979986125650079525899212629670620104865547588847503746674596381781998146909889265066853558113291078921124043531188617705982889725544459548570824122917312693465657 : Int) * 1099511627776 < ((4249424917177 : Int)+1) * 85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8280597334213211429981750998156200215135612920516726779987920846390678079997349530179980187424766507199678807541764352835539060525552172154618199956508226014555988553176711167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2))))) + ((q11EdgeS000G013082F04LogK : Rat) * L2.lo))) = N3.frac (4249424917177) 1099511627776 := root129_rdn_cert (4249424917177 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249424917241 : Int)-1) * 85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000 < (332131626229286196374053796848754929148124121314060965790350273623565060794104357476684687646497524037836703752862524475589523132784851801823271277434971438027277534187489922503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56971419736325263849711383290998261862512085768637059760419432376090592789571604303178963055216681680876141158270241228800424545971572608021029042835232064202534266869622243327 rfl
  have hInt119 : (332131626229286196374053796848754929148124121314060965790350273623565060794104357476684687646497524037836703752862524475589523132784851801823271277434971438027277534187489922503 : Int) * 1099511627776 ≤ (4249424917241 : Int) * 85936942551836278307779887074835182255628982005072429156197904331110952864524600327919784068769953979265829376762109081905894264339972652499525633510998016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28965522815511014458068503783836920393116896236435369395778471955020360074952996024740821013553272298389688218491867853105469718368400044478496590675765951797465733130377756672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2))))) + ((q11EdgeS000G013082F04LogUp - q11EdgeS000G013082F04LogDown) / q11EdgeS000G013082F04LogDown)) + ((q11EdgeS000G013082F04LogK : Rat) * L2.hi))) = N3.frac (4249424917241) 1099511627776 := root129_rup_cert (4249424917241 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G013082F04LogPositive.lo = N3.frac (4249424917177) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G013082F04LogPositive.hi = N3.frac (4249424917241) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249424917177 : Int) * 1099511627776 = (4249424917177 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2))))) + ((q11EdgeS000G013082F04LogK : Rat) * L2.lo))) = q11EdgeS000G013082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249424917241 : Int) * 1099511627776 = (4249424917241 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G013082F04LogY * q11EdgeS000G013082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082F04LogY) * q11EdgeS000G013082F04LogP6) / ((1 : Rat) - (q11EdgeS000G013082F04LogY ^ 2))))) + ((q11EdgeS000G013082F04LogUp - q11EdgeS000G013082F04LogDown) / q11EdgeS000G013082F04LogDown)) + ((q11EdgeS000G013082F04LogK : Rat) * L2.hi))) = q11EdgeS000G013082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G013082F04LogValue : QI := ⟨((4249424917177 : Rat) / 1099511627776), ((4249424917241 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G013082F04LogValue_exact : logI q11EdgeS000G013082F04LogArgument = q11EdgeS000G013082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082F04LogArgument q11EdgeS000G013082F04LogK q11EdgeS000G013082F04LogPositive q11EdgeS000G013082F04LogValue q11EdgeS000G013082F04LogK_exact q11EdgeS000G013082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F04LogArgument = N3.frac (7453963372213725053242442662249159825561) (156283508246437647231616054164025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156283508246437647231616054164025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156283508246437647231616054164024999999 rfl
  have hInt7 : (0 : Int) * 156283508246437647231616054164025000000 < (7453963372213725053242442662249159825561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7453963372213725053242442662249159825560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082F04LogPositive.lo = N3.frac (4249424917177) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G013082F04LogPositive.hi = N3.frac (4249424917241) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G013082F04LogValue.lo = N3.frac (4249424917177) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G013082F04LogValue.hi = N3.frac (4249424917241) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249424917177 : Int) * 1099511627776 = (4249424917177 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G013082F04LogPositive.lo = q11EdgeS000G013082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4249424917241 : Int) * 1099511627776 = (4249424917241 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G013082F04LogPositive.hi = q11EdgeS000G013082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082F04AtanMagnitude : Rat := ((86335829854273824581 : Rat) / 296404432500000000)
def q11EdgeS000G013082F04AtanReduced : Rat := ((296404432500000000 : Rat) / 86335829854273824581)
def q11EdgeS000G013082F04AtanRatio : Rat := ((296404432500000000 : Rat) / 86335829854273824581)
def q11EdgeS000G013082F04AtanDown : Rat := ((943698927 : Rat) / 274877906944)
def q11EdgeS000G013082F04AtanUp : Rat := ((3774795709 : Rat) / 1099511627776)
def q11EdgeS000G013082F04AtanIndex : Nat := 0
theorem q11EdgeS000G013082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082F04AtanArgument = q11EdgeS000G013082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082F04AtanArgument = N3.frac (86335829854273824581) (296404432500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (0 : Int) * 296404432500000000 ≤ (86335829854273824581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86335829854273824581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082F04AtanMagnitude = N3.frac (86335829854273824581) (296404432500000000) := rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86335829854273824581 : Int) * 296404432500000000 = (86335829854273824581 : Int) * 296404432500000000 := rfl
  have hBridge11 : q11EdgeS000G013082F04AtanArgument = q11EdgeS000G013082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082F04AtanMagnitude = q11EdgeS000G013082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G013082F04AtanMagnitude = N3.frac (86335829854273824581) (296404432500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt5 : (1 : Int) * 296404432500000000 < (86335829854273824581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86039425421773824580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (296404432500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 296404432500000000 * (86335829854273824581 : Int) = (296404432500000000 : Int) * 1 * (86335829854273824581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082F04AtanMagnitude) = N3.frac (296404432500000000) (86335829854273824581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082F04AtanReduced = N3.frac (296404432500000000) (86335829854273824581) := rfl
  have hInt14 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296404432500000000 : Int) * 86335829854273824581 = (296404432500000000 : Int) * 86335829854273824581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082F04AtanMagnitude) = q11EdgeS000G013082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082F04AtanIndex_exact : atIdx q11EdgeS000G013082F04AtanReduced = q11EdgeS000G013082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G013082F04AtanReduced = N3.frac (296404432500000000) (86335829854273824581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (86335829854273824581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86335829854273824580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (296404432500000000 : Int) * 8 < (1 : Int) * 86335829854273824581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83964594394273824580 rfl
  have hBridge13 : q11EdgeS000G013082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082F04AtanIndex]
theorem q11EdgeS000G013082F04AtanRatio_exact : (q11EdgeS000G013082F04AtanReduced - (q11EdgeS000G013082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082F04AtanReduced * ((q11EdgeS000G013082F04AtanIndex : Rat) / 4)) = q11EdgeS000G013082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G013082F04AtanReduced = N3.frac (296404432500000000) (86335829854273824581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((296404432500000000 : Int) * 1 - (0 : Int) * 86335829854273824581) * (86335829854273824581 : Int) = (296404432500000000 : Int) * 86335829854273824581 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082F04AtanReduced - ((q11EdgeS000G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (296404432500000000) (86335829854273824581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296404432500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 86335829854273824581 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082F04AtanReduced * ((q11EdgeS000G013082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082F04AtanReduced * ((q11EdgeS000G013082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (296404432500000000 : Int) * 1 * (86335829854273824581 : Int) = (296404432500000000 : Int) * 86335829854273824581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082F04AtanReduced - ((q11EdgeS000G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082F04AtanReduced * ((q11EdgeS000G013082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (296404432500000000) (86335829854273824581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082F04AtanRatio = N3.frac (296404432500000000) (86335829854273824581) := rfl
  have hInt35 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (86335829854273824581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (296404432500000000 : Int) * 86335829854273824581 = (296404432500000000 : Int) * 86335829854273824581 := rfl
  have hBridge38 : ((q11EdgeS000G013082F04AtanReduced - ((q11EdgeS000G013082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082F04AtanReduced * ((q11EdgeS000G013082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082F04AtanDown_exact : rdn q11EdgeS000G013082F04AtanRatio = q11EdgeS000G013082F04AtanDown := by
  have hBridge1 : q11EdgeS000G013082F04AtanRatio = N3.frac (296404432500000000) (86335829854273824581) := rfl
  have hInt2 : 0 < (86335829854273824581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3774795708 : Int) * 86335829854273824581 ≤ (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77565418634896301652 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 < ((3774795708 : Int)+1) * 86335829854273824581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8770411219377522928 rfl
  have hBridge5 : (rdn q11EdgeS000G013082F04AtanRatio) = N3.frac (3774795708) 1099511627776 := root129_rdn_cert (3774795708 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3774795708 : Int) * 274877906944 = (943698927 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082F04AtanRatio) = q11EdgeS000G013082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082F04AtanUp_exact : rup q11EdgeS000G013082F04AtanRatio = q11EdgeS000G013082F04AtanUp := by
  have hBridge1 : q11EdgeS000G013082F04AtanRatio = N3.frac (296404432500000000) (86335829854273824581) := rfl
  have hInt2 : 0 < (86335829854273824581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3774795709 : Int)-1) * 86335829854273824581 < (296404432500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77565418634896301651 rfl
  have hInt4 : (296404432500000000 : Int) * 1099511627776 ≤ (3774795709 : Int) * 86335829854273824581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8770411219377522929 rfl
  have hBridge5 : (rup q11EdgeS000G013082F04AtanRatio) = N3.frac (3774795709) 1099511627776 := root129_rup_cert (3774795709 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082F04AtanUp = N3.frac (3774795709) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3774795709 : Int) * 1099511627776 = (3774795709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082F04AtanRatio) = q11EdgeS000G013082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082F04AtanH0 : Rat := ((948107049137359761199339086354475966166973536718194148102127355117540959724400866420867071819002809406270676841716477 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G013082F04AtanH1 : Rat := ((12548052875276187539218702518316698975722850043850709199113497534934589011923718452820721307881 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G013082F04AtanH2 : Rat := ((33214374663151195010552498739329414802815480211362461529091796338691517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G013082F04AtanH3 : Rat := ((62798322786497364788919150421316487507694599111 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G013082F04AtanH4 : Rat := ((831128485876074169048535 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G013082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082F04AtanP1 : Rat := ((890567664820951329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G013082F04AtanP2 : Rat := ((793110765624642311324411996586866241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G013082F04AtanP3 : Rat := ((706318802486694541115499958605349220069362328494184289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G013082F04AtanP4 : Rat := ((629024686549706308161923140673077386337900355581722815600066056825470081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G013082F04AtanP5 : Rat := ((560189046215302819142617843381980265173586269169129988968841500049246307576719968046687649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G013082F04AtanP6 : Rat := ((498886250746238214678150925137986783513291831582455378558875933702838938155007324378944289736347695494435521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G013082F04AtanH6_exact : hsum (-q11EdgeS000G013082F04AtanDown ^ 2) 6 0 = q11EdgeS000G013082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge8 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (-890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082F04AtanH5_exact : hsum (-q11EdgeS000G013082F04AtanDown ^ 2) 5 1 = q11EdgeS000G013082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge8 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (-890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-890567664820951329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH6)) = q11EdgeS000G013082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F04AtanDown ^ 2) 5 0 q11EdgeS000G013082F04AtanH6 q11EdgeS000G013082F04AtanH5 q11EdgeS000G013082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fcc6bc9e76cc6c38 : q11EdgeS000G013082F04AtanH4 = N3.frac (831128485876074169048535) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanH4_exact : hsum (-q11EdgeS000G013082F04AtanDown ^ 2) 4 2 = q11EdgeS000G013082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge8 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (-890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F04AtanH4 = N3.frac (831128485876074169048535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fcc6bc9e76cc6c38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-890567664820951329 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-890567664820951329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH5) = N3.frac (-890567664820951329) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-890567664820951329 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831128485876074169048535 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH5)) = N3.frac (831128485876074169048535) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831128485876074169048535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831128485876074169048535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH5)) = q11EdgeS000G013082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F04AtanDown ^ 2) 4 1 q11EdgeS000G013082F04AtanH5 q11EdgeS000G013082F04AtanH4 q11EdgeS000G013082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_56cbcd1c3831cc77 : q11EdgeS000G013082F04AtanH3 = N3.frac (62798322786497364788919150421316487507694599111) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanH3_exact : hsum (-q11EdgeS000G013082F04AtanDown ^ 2) 3 3 = q11EdgeS000G013082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge8 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (-890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F04AtanH3 = N3.frac (62798322786497364788919150421316487507694599111) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_56cbcd1c3831cc77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F04AtanH4 = N3.frac (831128485876074169048535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fcc6bc9e76cc6c38
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-890567664820951329 : Int) * (831128485876074169048535 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-82241794981425377918890637328356163750335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH4) = N3.frac (-82241794981425377918890637328356163750335) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-82241794981425377918890637328356163750335 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62798322786497364788919150421316487507694599111 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH4)) = N3.frac (62798322786497364788919150421316487507694599111) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62798322786497364788919150421316487507694599111 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62798322786497364788919150421316487507694599111 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH4)) = q11EdgeS000G013082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F04AtanDown ^ 2) 3 2 q11EdgeS000G013082F04AtanH4 q11EdgeS000G013082F04AtanH3 q11EdgeS000G013082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e295b73d0257f464 : q11EdgeS000G013082F04AtanH2 = N3.frac (33214374663151195010552498739329414802815480211362461529091796338691517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanH2_exact : hsum (-q11EdgeS000G013082F04AtanDown ^ 2) 2 4 = q11EdgeS000G013082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge8 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (-890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F04AtanH2 = N3.frac (33214374663151195010552498739329414802815480211362461529091796338691517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e295b73d0257f464
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F04AtanH3 = N3.frac (62798322786497364788919150421316487507694599111) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_56cbcd1c3831cc77
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-890567664820951329 : Int) * (62798322786497364788919150421316487507694599111 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-55926155678643295452769575754037421096343441504753525570297668519 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH3) = N3.frac (-55926155678643295452769575754037421096343441504753525570297668519) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-55926155678643295452769575754037421096343441504753525570297668519 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33214374663151195010552498739329414802815480211362461529091796338691517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH3)) = N3.frac (33214374663151195010552498739329414802815480211362461529091796338691517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33214374663151195010552498739329414802815480211362461529091796338691517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33214374663151195010552498739329414802815480211362461529091796338691517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH3)) = q11EdgeS000G013082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F04AtanDown ^ 2) 2 3 q11EdgeS000G013082F04AtanH3 q11EdgeS000G013082F04AtanH2 q11EdgeS000G013082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_19dedb4a877c4201 : q11EdgeS000G013082F04AtanH1 = N3.frac (12548052875276187539218702518316698975722850043850709199113497534934589011923718452820721307881) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanH1_exact : hsum (-q11EdgeS000G013082F04AtanDown ^ 2) 1 5 = q11EdgeS000G013082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge8 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (-890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F04AtanH1 = N3.frac (12548052875276187539218702518316698975722850043850709199113497534934589011923718452820721307881) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_19dedb4a877c4201
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F04AtanH2 = N3.frac (33214374663151195010552498739329414802815480211362461529091796338691517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e295b73d0257f464
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-890567664820951329 : Int) * (33214374663151195010552498739329414802815480211362461529091796338691517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-29579648082250731640974095023498784731753710486034935042544362799931539478552423002176093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH2) = N3.frac (-29579648082250731640974095023498784731753710486034935042544362799931539478552423002176093) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-29579648082250731640974095023498784731753710486034935042544362799931539478552423002176093 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12548052875276187539218702518316698975722850043850709199113497534934589011923718452820721307881 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH2)) = N3.frac (12548052875276187539218702518316698975722850043850709199113497534934589011923718452820721307881) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12548052875276187539218702518316698975722850043850709199113497534934589011923718452820721307881 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12548052875276187539218702518316698975722850043850709199113497534934589011923718452820721307881 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH2)) = q11EdgeS000G013082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F04AtanDown ^ 2) 1 4 q11EdgeS000G013082F04AtanH2 q11EdgeS000G013082F04AtanH1 q11EdgeS000G013082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_46f8e7564a2d6fb7 : q11EdgeS000G013082F04AtanH0 = N3.frac (948107049137359761199339086354475966166973536718194148102127355117540959724400866420867071819002809406270676841716477) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanH0_exact : hsum (-q11EdgeS000G013082F04AtanDown ^ 2) 0 6 = q11EdgeS000G013082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge8 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (-890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082F04AtanH0 = N3.frac (948107049137359761199339086354475966166973536718194148102127355117540959724400866420867071819002809406270676841716477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_46f8e7564a2d6fb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082F04AtanH1 = N3.frac (12548052875276187539218702518316698975722850043850709199113497534934589011923718452820721307881) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_19dedb4a877c4201
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-890567664820951329 : Int) * (12548052875276187539218702518316698975722850043850709199113497534934589011923718452820721307881 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-3724963382394846125316055229741017757689477380662345378454922121720402250763916288709939165473200638809175041283 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH1) = N3.frac (-3724963382394846125316055229741017757689477380662345378454922121720402250763916288709939165473200638809175041283) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-3724963382394846125316055229741017757689477380662345378454922121720402250763916288709939165473200638809175041283 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948107049137359761199339086354475966166973536718194148102127355117540959724400866420867071819002809406270676841716477 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH1)) = N3.frac (948107049137359761199339086354475966166973536718194148102127355117540959724400866420867071819002809406270676841716477) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948107049137359761199339086354475966166973536718194148102127355117540959724400866420867071819002809406270676841716477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948107049137359761199339086354475966166973536718194148102127355117540959724400866420867071819002809406270676841716477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082F04AtanDown ^ 2)) * q11EdgeS000G013082F04AtanH1)) = q11EdgeS000G013082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082F04AtanDown ^ 2) 0 5 q11EdgeS000G013082F04AtanH1 q11EdgeS000G013082F04AtanH0 q11EdgeS000G013082F04AtanH1_exact hBridge33
theorem q11EdgeS000G013082F04AtanP0_exact : (q11EdgeS000G013082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G013082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_03eb2f330cb5878d : q11EdgeS000G013082F04AtanP1 = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanP1_exact : (q11EdgeS000G013082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G013082F04AtanP1 = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_03eb2f330cb5878d
  have hBridge2 : q11EdgeS000G013082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge10 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (890567664820951329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F04AtanP0 * (q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (890567664820951329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (890567664820951329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F04AtanP0 * (q11EdgeS000G013082F04AtanDown ^ 2)) = q11EdgeS000G013082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04AtanDown ^ 2) 0 q11EdgeS000G013082F04AtanP0 q11EdgeS000G013082F04AtanP1 q11EdgeS000G013082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2cf3cdb9310b61ed : q11EdgeS000G013082F04AtanP2 = N3.frac (793110765624642311324411996586866241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanP2_exact : (q11EdgeS000G013082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G013082F04AtanP2 = N3.frac (793110765624642311324411996586866241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2cf3cdb9310b61ed
  have hBridge2 : q11EdgeS000G013082F04AtanP1 = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_03eb2f330cb5878d
  have hBridge3 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge10 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (890567664820951329 : Int) * (890567664820951329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (793110765624642311324411996586866241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F04AtanP1 * (q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (793110765624642311324411996586866241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (793110765624642311324411996586866241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (793110765624642311324411996586866241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F04AtanP1 * (q11EdgeS000G013082F04AtanDown ^ 2)) = q11EdgeS000G013082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04AtanDown ^ 2) 1 q11EdgeS000G013082F04AtanP1 q11EdgeS000G013082F04AtanP2 q11EdgeS000G013082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0bddf0bd647302cc : q11EdgeS000G013082F04AtanP3 = N3.frac (706318802486694541115499958605349220069362328494184289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanP3_exact : (q11EdgeS000G013082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G013082F04AtanP3 = N3.frac (706318802486694541115499958605349220069362328494184289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0bddf0bd647302cc
  have hBridge2 : q11EdgeS000G013082F04AtanP2 = N3.frac (793110765624642311324411996586866241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2cf3cdb9310b61ed
  have hBridge3 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge10 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (793110765624642311324411996586866241 : Int) * (890567664820951329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (706318802486694541115499958605349220069362328494184289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F04AtanP2 * (q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (706318802486694541115499958605349220069362328494184289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (706318802486694541115499958605349220069362328494184289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (706318802486694541115499958605349220069362328494184289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F04AtanP2 * (q11EdgeS000G013082F04AtanDown ^ 2)) = q11EdgeS000G013082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04AtanDown ^ 2) 2 q11EdgeS000G013082F04AtanP2 q11EdgeS000G013082F04AtanP3 q11EdgeS000G013082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6656f7ba569a3fba : q11EdgeS000G013082F04AtanP4 = N3.frac (629024686549706308161923140673077386337900355581722815600066056825470081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanP4_exact : (q11EdgeS000G013082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G013082F04AtanP4 = N3.frac (629024686549706308161923140673077386337900355581722815600066056825470081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6656f7ba569a3fba
  have hBridge2 : q11EdgeS000G013082F04AtanP3 = N3.frac (706318802486694541115499958605349220069362328494184289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0bddf0bd647302cc
  have hBridge3 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge10 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (706318802486694541115499958605349220069362328494184289 : Int) * (890567664820951329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (629024686549706308161923140673077386337900355581722815600066056825470081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F04AtanP3 * (q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (629024686549706308161923140673077386337900355581722815600066056825470081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (629024686549706308161923140673077386337900355581722815600066056825470081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (629024686549706308161923140673077386337900355581722815600066056825470081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F04AtanP3 * (q11EdgeS000G013082F04AtanDown ^ 2)) = q11EdgeS000G013082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04AtanDown ^ 2) 3 q11EdgeS000G013082F04AtanP3 q11EdgeS000G013082F04AtanP4 q11EdgeS000G013082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2ff346a7a602329 : q11EdgeS000G013082F04AtanP5 = N3.frac (560189046215302819142617843381980265173586269169129988968841500049246307576719968046687649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanP5_exact : (q11EdgeS000G013082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G013082F04AtanP5 = N3.frac (560189046215302819142617843381980265173586269169129988968841500049246307576719968046687649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a2ff346a7a602329
  have hBridge2 : q11EdgeS000G013082F04AtanP4 = N3.frac (629024686549706308161923140673077386337900355581722815600066056825470081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6656f7ba569a3fba
  have hBridge3 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge10 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (629024686549706308161923140673077386337900355581722815600066056825470081 : Int) * (890567664820951329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (560189046215302819142617843381980265173586269169129988968841500049246307576719968046687649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F04AtanP4 * (q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (560189046215302819142617843381980265173586269169129988968841500049246307576719968046687649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (560189046215302819142617843381980265173586269169129988968841500049246307576719968046687649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (560189046215302819142617843381980265173586269169129988968841500049246307576719968046687649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F04AtanP4 * (q11EdgeS000G013082F04AtanDown ^ 2)) = q11EdgeS000G013082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04AtanDown ^ 2) 4 q11EdgeS000G013082F04AtanP4 q11EdgeS000G013082F04AtanP5 q11EdgeS000G013082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb70dd02b2724080 : q11EdgeS000G013082F04AtanP6 = N3.frac (498886250746238214678150925137986783513291831582455378558875933702838938155007324378944289736347695494435521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanP6_exact : (q11EdgeS000G013082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G013082F04AtanP6 = N3.frac (498886250746238214678150925137986783513291831582455378558875933702838938155007324378944289736347695494435521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fb70dd02b2724080
  have hBridge2 : q11EdgeS000G013082F04AtanP5 = N3.frac (560189046215302819142617843381980265173586269169129988968841500049246307576719968046687649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a2ff346a7a602329
  have hBridge3 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (943698927 : Int) * (943698927 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (890567664820951329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082F04AtanDown ^ 2) = (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanDown) := pow_two q11EdgeS000G013082F04AtanDown
  have hBridge10 : (q11EdgeS000G013082F04AtanDown ^ 2) = N3.frac (890567664820951329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (560189046215302819142617843381980265173586269169129988968841500049246307576719968046687649 : Int) * (890567664820951329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (498886250746238214678150925137986783513291831582455378558875933702838938155007324378944289736347695494435521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082F04AtanP5 * (q11EdgeS000G013082F04AtanDown ^ 2)) = N3.frac (498886250746238214678150925137986783513291831582455378558875933702838938155007324378944289736347695494435521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (498886250746238214678150925137986783513291831582455378558875933702838938155007324378944289736347695494435521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (498886250746238214678150925137986783513291831582455378558875933702838938155007324378944289736347695494435521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082F04AtanP5 * (q11EdgeS000G013082F04AtanDown ^ 2)) = q11EdgeS000G013082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082F04AtanDown ^ 2) 5 q11EdgeS000G013082F04AtanP5 q11EdgeS000G013082F04AtanP6 q11EdgeS000G013082F04AtanP5_exact hBridge19
def q11EdgeS000G013082F04AtanSeries : QI := ⟨((878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177 : Rat) / (5005 * 2 ^ 494)), ((878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G013082F04AtanShifted : QI := ⟨((878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177 : Rat) / (5005 * 2 ^ 494)), ((878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G013082F04AtanPositive : QI := ⟨((7652822906129802709230020573253945700916614985926285522395412619690419913961918824452090289061655381138581395530742493399716568312447274525689061085146590386326087757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7652822906134243417036537519542946436491672882235492881494823395126900851648199183597604441771689988842569666125134289562005928814833382753739919966783872150225278899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G013082F04AtanValue : QI := ⟨((430833511325 : Rat) / 274877906944), ((861667022651 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_66a0e6cbb1a05626 : q11EdgeS000G013082F04AtanSeries.lo = N3.frac (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc958bfcf9ac80a6 : q11EdgeS000G013082F04AtanSeries.hi = N3.frac (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanSeries_exact : atser q11EdgeS000G013082F04AtanRatio = q11EdgeS000G013082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082F04AtanRatio q11EdgeS000G013082F04AtanDown q11EdgeS000G013082F04AtanUp q11EdgeS000G013082F04AtanH0 q11EdgeS000G013082F04AtanP6 q11EdgeS000G013082F04AtanSeries
    q11EdgeS000G013082F04AtanDown_exact q11EdgeS000G013082F04AtanUp_exact q11EdgeS000G013082F04AtanH0_exact q11EdgeS000G013082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F04AtanDown = N3.frac (943698927) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G013082F04AtanUp = N3.frac (3774795709) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082F04AtanH0 = N3.frac (948107049137359761199339086354475966166973536718194148102127355117540959724400866420867071819002809406270676841716477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_46f8e7564a2d6fb7
  have hBridge7 : q11EdgeS000G013082F04AtanP6 = N3.frac (498886250746238214678150925137986783513291831582455378558875933702838938155007324378944289736347695494435521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_fb70dd02b2724080
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (943698927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 943698927 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (943698927 : Int) * (948107049137359761199339086354475966166973536718194148102127355117540959724400866420867071819002809406270676841716477 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (894727604952062682256792528901879310919061229438354918941656671441771362570467313359242586085224889446683144807091588183120179 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanH0) = N3.frac (894727604952062682256792528901879310919061229438354918941656671441771362570467313359242586085224889446683144807091588183120179) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (943698927 : Int) * (498886250746238214678150925137986783513291831582455378558875933702838938155007324378944289736347695494435521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (470798419524277952478166678396775454541674791702227852771390024961492242790699771693550667616968433137021535638385967 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanP6) = N3.frac (470798419524277952478166678396775454541674791702227852771390024961492242790699771693550667616968433137021535638385967) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (470798419524277952478166678396775454541674791702227852771390024961492242790699771693550667616968433137021535638385967 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (470798419524277952478166678396775454541674791702227852771390024961492242790699771693550667616968433137021535638385967 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanP6) / (13 : Rat)) = N3.frac (470798419524277952478166678396775454541674791702227852771390024961492242790699771693550667616968433137021535638385967) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((894727604952062682256792528901879310919061229438354918941656671441771362570467313359242586085224889446683144807091588183120179 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (470798419524277952478166678396775454541674791702227852771390024961492242790699771693550667616968433137021535638385967 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanH0) - ((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanP6) / (13 : Rat))) = N3.frac (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((894727604952062682256792528901879310919061229438354918941656671441771362570467313359242586085224889446683144807091588183120179 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (470798419524277952478166678396775454541674791702227852771390024961492242790699771693550667616968433137021535638385967 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (878848183808161550185433914688162110887388077519750388331805628438482178867322762030507177611925577085050324917889622412722458431710075016093771086767 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanH0) + ((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanP6) / (13 : Rat))) = N3.frac (878848183808161550185433914688162110887388077519750388331805628438482178867322762030507177611925577085050324917889622412722458431710075016093771086767) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3774795709 : Int) * 274877906944 - (943698927 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G013082F04AtanUp - q11EdgeS000G013082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((878848183808161550185433914688162110887388077519750388331805628438482178867322762030507177611925577085050324917889622412722458431710075016093771086767 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanH0) + ((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G013082F04AtanUp - q11EdgeS000G013082F04AtanDown)) = N3.frac (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082F04AtanSeries.lo = N3.frac (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66a0e6cbb1a05626
  have hBridge52 : q11EdgeS000G013082F04AtanSeries.hi = N3.frac (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc958bfcf9ac80a6
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanH0) - ((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanP6) / (13 : Rat))) = q11EdgeS000G013082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanH0) + ((q11EdgeS000G013082F04AtanDown * q11EdgeS000G013082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G013082F04AtanUp - q11EdgeS000G013082F04AtanDown)) = q11EdgeS000G013082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e16d1d0ef36600b9 : q11EdgeS000G013082F04AtanShifted.lo = N3.frac (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a5e54a384b6a566 : q11EdgeS000G013082F04AtanShifted.hi = N3.frac (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanShifted_exact : atanS q11EdgeS000G013082F04AtanReduced = q11EdgeS000G013082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082F04AtanReduced q11EdgeS000G013082F04AtanRatio q11EdgeS000G013082F04AtanIndex q11EdgeS000G013082F04AtanSeries q11EdgeS000G013082F04AtanShifted
    q11EdgeS000G013082F04AtanIndex_exact q11EdgeS000G013082F04AtanRatio_exact q11EdgeS000G013082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F04AtanSeries.lo = N3.frac (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_66a0e6cbb1a05626
  have hBridge5 : q11EdgeS000G013082F04AtanSeries.hi = N3.frac (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc958bfcf9ac80a6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082F04AtanSeries.lo) = N3.frac (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082F04AtanSeries.hi) = N3.frac (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082F04AtanShifted.lo = N3.frac (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e16d1d0ef36600b9
  have hBridge17 : q11EdgeS000G013082F04AtanShifted.hi = N3.frac (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a5e54a384b6a566
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082F04AtanSeries.lo) = q11EdgeS000G013082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082F04AtanSeries.hi) = q11EdgeS000G013082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_04850ab415cc549d : q11EdgeS000G013082F04AtanPositive.lo = N3.frac (7652822906129802709230020573253945700916614985926285522395412619690419913961918824452090289061655381138581395530742493399716568312447274525689061085146590386326087757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_75cc53cf4aed1820 : q11EdgeS000G013082F04AtanPositive.hi = N3.frac (7652822906134243417036537519542946436491672882235492881494823395126900851648199183597604441771689988842569666125134289562005928814833382753739919966783872150225278899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082F04AtanPositive_exact : atanP q11EdgeS000G013082F04AtanMagnitude = q11EdgeS000G013082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082F04AtanMagnitude q11EdgeS000G013082F04AtanReduced q11EdgeS000G013082F04AtanShifted q11EdgeS000G013082F04AtanPositive
    q11EdgeS000G013082F04AtanReduced_exact q11EdgeS000G013082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F04AtanMagnitude = N3.frac (86335829854273824581) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (1 : Int) * 296404432500000000 < (86335829854273824581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86039425421773824580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082F04AtanShifted.lo = N3.frac (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e16d1d0ef36600b9
  have hBridge24 : q11EdgeS000G013082F04AtanShifted.hi = N3.frac (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7a5e54a384b6a566
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (878848184040982530351802713868921513030073689963908788987167349507849119468865138798990800411771094449683070238313073333641640547379878609771617696687 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7652822906129802709230020573253945700916614985926285522395412619690419913961918824452090289061655381138581395530742493399716568312447274525689061085146590386326087757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082F04AtanShifted.hi) = N3.frac (7652822906129802709230020573253945700916614985926285522395412619690419913961918824452090289061655381138581395530742493399716568312447274525689061085146590386326087757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (878848183808161550185433914687799596104354383496342199989440111338485089277712046583873207292705228058101486093685588398657392738194568433652213892177 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7652822906134243417036537519542946436491672882235492881494823395126900851648199183597604441771689988842569666125134289562005928814833382753739919966783872150225278899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082F04AtanShifted.lo) = N3.frac (7652822906134243417036537519542946436491672882235492881494823395126900851648199183597604441771689988842569666125134289562005928814833382753739919966783872150225278899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082F04AtanPositive.lo = N3.frac (7652822906129802709230020573253945700916614985926285522395412619690419913961918824452090289061655381138581395530742493399716568312447274525689061085146590386326087757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_04850ab415cc549d
  have hBridge46 : q11EdgeS000G013082F04AtanPositive.hi = N3.frac (7652822906134243417036537519542946436491672882235492881494823395126900851648199183597604441771689988842569666125134289562005928814833382753739919966783872150225278899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75cc53cf4aed1820
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7652822906129802709230020573253945700916614985926285522395412619690419913961918824452090289061655381138581395530742493399716568312447274525689061085146590386326087757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7652822906129802709230020573253945700916614985926285522395412619690419913961918824452090289061655381138581395530742493399716568312447274525689061085146590386326087757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082F04AtanShifted.hi) = q11EdgeS000G013082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7652822906134243417036537519542946436491672882235492881494823395126900851648199183597604441771689988842569666125134289562005928814833382753739919966783872150225278899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7652822906134243417036537519542946436491672882235492881494823395126900851648199183597604441771689988842569666125134289562005928814833382753739919966783872150225278899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082F04AtanShifted.lo) = q11EdgeS000G013082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082F04AtanValue_exact : atanI q11EdgeS000G013082F04AtanArgument = q11EdgeS000G013082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082F04AtanArgument q11EdgeS000G013082F04AtanMagnitude q11EdgeS000G013082F04AtanPositive q11EdgeS000G013082F04AtanValue
    q11EdgeS000G013082F04AtanMagnitude_exact q11EdgeS000G013082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F04AtanArgument = N3.frac (86335829854273824581) (296404432500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (296404432500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296404432499999999 rfl
  have hInt7 : (0 : Int) * 296404432500000000 ≤ (86335829854273824581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86335829854273824581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082F04AtanPositive.lo = N3.frac (7652822906129802709230020573253945700916614985926285522395412619690419913961918824452090289061655381138581395530742493399716568312447274525689061085146590386326087757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_04850ab415cc549d
  have hBridge10 : q11EdgeS000G013082F04AtanPositive.hi = N3.frac (7652822906134243417036537519542946436491672882235492881494823395126900851648199183597604441771689988842569666125134289562005928814833382753739919966783872150225278899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_75cc53cf4aed1820
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1723334045300 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7652822906129802709230020573253945700916614985926285522395412619690419913961918824452090289061655381138581395530742493399716568312447274525689061085146590386326087757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1652358178091328297030575764904488599538420758814130140018072812394149303584842151976469890302547286420934427995639551682197866647323912593653011245709442032894738432 rfl
  have hInt13 : (7652822906129802709230020573253945700916614985926285522395412619690419913961918824452090289061655381138581395530742493399716568312447274525689061085146590386326087757 : Int) * 1099511627776 < ((1723334045300 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3230251663887278302364703652318885575546496023697801300622577369769908681662947513242946374020195624721232381461435494440213732813562921143216467154290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G013082F04AtanPositive.lo) = N3.frac (1723334045300) 1099511627776 := root129_rdn_cert (1723334045300 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1723334045302 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7652822906134243417036537519542946436491672882235492881494823395126900851648199183597604441771689988842569666125134289562005928814833382753739919966783872150225278899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1652358204933759772783257644274373420832309996013505802016975318867032225119206981412646871885537743729646473637729138264417257060343951520658121078469607343075098623 rfl
  have hInt17 : (7652822906134243417036537519542946436491672882235492881494823395126900851648199183597604441771689988842569666125134289562005928814833382753739919966783872150225278899 : Int) * 1099511627776 ≤ (1723334045302 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3230251637044846826612021772949000754252606786498425638623674863297025760128582683806769392437205167412520335819345907857994342400542882216211357321530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G013082F04AtanPositive.hi) = N3.frac (1723334045302) 1099511627776 := root129_rup_cert (1723334045302 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082F04AtanValue.lo = N3.frac (430833511325) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G013082F04AtanValue.hi = N3.frac (861667022651) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723334045300 : Int) * 274877906944 = (430833511325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082F04AtanPositive.lo) = q11EdgeS000G013082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723334045302 : Int) * 549755813888 = (861667022651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082F04AtanPositive.hi) = q11EdgeS000G013082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082F04 : EV := ⟨⟨((1780256486663 : Rat) / 274877906944), ((3560512973437 : Rat) / 549755813888)⟩, ⟨((4249424917177 : Rat) / 2199023255552), ((4249424917241 : Rat) / 2199023255552)⟩, ⟨((430833511325 : Rat) / 274877906944), ((861667022651 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G013082F04AtU_exact : edge q11EdgeS000G013082F04U q11EdgeS000G013082Y = q11EdgeS000G013082F04 := by
  refine q11Edge082_exact q11EdgeS000G013082F04U q11EdgeS000G013082Y q11EdgeS000G013082F04LogArgument q11EdgeS000G013082F04AtanArgument q11EdgeS000G013082F04LogValue q11EdgeS000G013082F04AtanValue q11EdgeS000G013082F04
    q11EdgeS000G013082F04LogArgument_exact q11EdgeS000G013082F04AtanArgument_exact q11EdgeS000G013082F04LogValue_exact q11EdgeS000G013082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082F04U = N3.frac (86335829854273824581) (12501340258005845000) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (12501340258005845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501340258005844999 rfl
  have hInt18 : (0 : Int) * 12501340258005845000 ≤ (86335829854273824581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86335829854273824581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082F04LogValue.lo = N3.frac (4249424917177) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G013082F04LogValue.hi = N3.frac (4249424917241) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249424917177 : Int) * (2199023255552 : Int) = (4249424917177 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.lo) = N3.frac (4249424917177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4249424917241 : Int) * (2199023255552 : Int) = (4249424917241 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.hi) = N3.frac (4249424917241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082F04AtanValue.lo = N3.frac (430833511325) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G013082F04AtanValue.hi = N3.frac (861667022651) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249424917177 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050401661625 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050401661625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5943943341172603870993448960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (86335829854273824581 : Int) * (2050401661625 : Int) * (5943943341172603870993448960 : Int) = (38275271133184071681865117709 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.lo) - (1 : Rat))) = N3.frac (38275271133184071681865117709) (5943943341172603870993448960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1263361119160077798866944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (430833511325 : Int) * (1263361119160077798866944 : Int) = (46948883244951819140625 : Int) * 2500268051601169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082F04AtanValue.lo) = N3.frac (46948883244951819140625) (1263361119160077798866944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5943943341172603870993448960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1263361119160077798866944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219925903623386343226757611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((38275271133184071681865117709 : Int) * 1263361119160077798866944 + (46948883244951819140625 : Int) * 5943943341172603870993448960) * (219925903623386343226757611520 : Int) = (1424357893523091864905009355233 : Int) * 5943943341172603870993448960 * 1263361119160077798866944 := rfl
  have hBridge57 : ((q11EdgeS000G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F04AtanValue.lo)) = N3.frac (1424357893523091864905009355233) (219925903623386343226757611520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4249424917241 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050401661689 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.hi) - (1 : Rat)) = N3.frac (2050401661689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (86335829854273824581 : Int) * (2050401661689 : Int) * (27490737952923292903344701440000 : Int) = (177023128996501824639299694177309 : Int) * 12501340258005845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.hi) - (1 : Rat))) = N3.frac (177023128996501824639299694177309) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (861667022651 : Int) * (42954278051442645161476096 : Int) = (1596262030330214378484375 : Int) * 2500268051601169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082F04AtanValue.hi) = N3.frac (1596262030330214378484375) (42954278051442645161476096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (42954278051442645161476096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27490737952923292903344701440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((177023128996501824639299694177309 : Int) * 42954278051442645161476096 + (1596262030330214378484375 : Int) * 27490737952923292903344701440000) * (27490737952923292903344701440000 : Int) = (178044736695913161841529694177309 : Int) * 27490737952923292903344701440000 * 42954278051442645161476096 := rfl
  have hBridge77 : ((q11EdgeS000G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F04AtanValue.hi)) = N3.frac (178044736695913161841529694177309) (27490737952923292903344701440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219925903623386343226757611520 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7121025946652 : Int) * 219925903623386343226757611520 ≤ (1424357893523091864905009355233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147972163840114917989593120768 rfl
  have hInt80 : (1424357893523091864905009355233 : Int) * 1099511627776 < ((7121025946652 : Int)+1) * 219925903623386343226757611520 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71953739783271425237164490751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F04AtanValue.lo))) = N3.frac (7121025946652) 1099511627776 := root129_rdn_cert (7121025946652 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27490737952923292903344701440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7121025946874 : Int)-1) * 27490737952923292903344701440000 < (178044736695913161841529694177309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19690957745919962249001156214783 rfl
  have hInt84 : (178044736695913161841529694177309 : Int) * 1099511627776 ≤ (7121025946874 : Int) * 27490737952923292903344701440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7799780207003330654343545225216 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F04AtanValue.hi))) = N3.frac (7121025946874) 1099511627776 := root129_rup_cert (7121025946874 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082F04.g.lo = N3.frac (1780256486663) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7121025946652 : Int) * 274877906944 = (1780256486663 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F04AtanValue.lo))) = q11EdgeS000G013082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082F04.g.hi = N3.frac (3560512973437) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7121025946874 : Int) * 549755813888 = (3560512973437 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082F04AtanValue.hi))) = q11EdgeS000G013082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082F04.l.lo = N3.frac (4249424917177) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249424917177 : Int) * 2199023255552 = (4249424917177 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.lo) = q11EdgeS000G013082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082F04.l.hi = N3.frac (4249424917241) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4249424917241 : Int) * 2199023255552 = (4249424917241 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082F04LogValue.hi) = q11EdgeS000G013082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082F04.a.lo = N3.frac (430833511325) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430833511325 : Int) * 274877906944 = (430833511325 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G013082F04AtanValue.lo = q11EdgeS000G013082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082F04.a.hi = N3.frac (861667022651) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (861667022651 : Int) * 549755813888 = (861667022651 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G013082F04AtanValue.hi = q11EdgeS000G013082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082F04_exact : edge (q11EdgeS000G013082X + frequencyEdge 4) q11EdgeS000G013082Y = q11EdgeS000G013082F04 := by
  rw [q11EdgeS000G013082F04U_exact]
  exact q11EdgeS000G013082F04AtU_exact

end Li2Lean.P0.Q11Data
end
