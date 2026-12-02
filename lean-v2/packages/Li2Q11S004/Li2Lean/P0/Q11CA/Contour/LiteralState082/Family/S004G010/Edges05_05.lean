/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G010.Coordinates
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
def q11EdgeS004G010082P05U : Rat := ((55714957092159000677 : Rat) / 43066943433321302500)
def q11EdgeS004G010082P05LogArgument : Rat := ((3924457295682690498579598808783286458329 : Rat) / 1854761616688896858673866200296506250000)
def q11EdgeS004G010082P05AtanArgument : Rat := ((55714957092159000677 : Rat) / 28640894746875000000)
theorem q11EdgeS004G010082P05U_exact : q11EdgeS004G010082X - pinnedEdge 5 = q11EdgeS004G010082P05U := by
  have hBridge1 : q11EdgeS004G010082X = N3.frac (186797065192630280729) (86133886866642605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (86133886866642605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186797065192630280729 : Int) * 32 - (28 : Int) * 86133886866642605000) * (43066943433321302500 : Int) = (55714957092159000677 : Int) * 86133886866642605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G010082X - pinnedEdge 5) = N3.frac (55714957092159000677) (43066943433321302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G010082P05U = N3.frac (55714957092159000677) (43066943433321302500) := rfl
  have hInt9 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55714957092159000677 : Int) * 43066943433321302500 = (55714957092159000677 : Int) * 43066943433321302500 := rfl
  have hBridge12 : (q11EdgeS004G010082X - pinnedEdge 5) = q11EdgeS004G010082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G010082P05LogArgument_exact : q11EdgeS004G010082P05U ^ 2 + q11EdgeS004G010082Y ^ 2 = q11EdgeS004G010082P05LogArgument := by
  have hBridge1 : q11EdgeS004G010082P05U = N3.frac (55714957092159000677) (43066943433321302500) := rfl
  have hInt2 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55714957092159000677 : Int) * (55714957092159000677 : Int) * (1854761616688896858673866200296506250000 : Int) = (3104156443781118528257333183783286458329 : Int) * 43066943433321302500 * 43066943433321302500 := rfl
  have hBridge6 : (q11EdgeS004G010082P05U * q11EdgeS004G010082P05U) = N3.frac (3104156443781118528257333183783286458329) (1854761616688896858673866200296506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05U ^ 2) = (q11EdgeS004G010082P05U * q11EdgeS004G010082P05U) := pow_two q11EdgeS004G010082P05U
  have hBridge8 : (q11EdgeS004G010082P05U ^ 2) = N3.frac (3104156443781118528257333183783286458329) (1854761616688896858673866200296506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt10 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11456357898750000 : Int) * (11456357898750000 : Int) * (296761858670223497387818592047441 : Int) = (131248136304251515251562500000000 : Int) * 17226777373328521 * 17226777373328521 := rfl
  have hBridge14 : (q11EdgeS004G010082Y * q11EdgeS004G010082Y) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G010082Y ^ 2) = (q11EdgeS004G010082Y * q11EdgeS004G010082Y) := pow_two q11EdgeS004G010082Y
  have hBridge16 : (q11EdgeS004G010082Y ^ 2) = N3.frac (131248136304251515251562500000000) (296761858670223497387818592047441) := hBridge15.trans hBridge14
  have hInt17 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (296761858670223497387818592047441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3104156443781118528257333183783286458329 : Int) * 296761858670223497387818592047441 + (131248136304251515251562500000000 : Int) * 1854761616688896858673866200296506250000) * (1854761616688896858673866200296506250000 : Int) = (3924457295682690498579598808783286458329 : Int) * 1854761616688896858673866200296506250000 * 296761858670223497387818592047441 := rfl
  have hBridge21 : ((q11EdgeS004G010082P05U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = N3.frac (3924457295682690498579598808783286458329) (1854761616688896858673866200296506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G010082P05LogArgument = N3.frac (3924457295682690498579598808783286458329) (1854761616688896858673866200296506250000) := rfl
  have hInt23 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3924457295682690498579598808783286458329 : Int) * 1854761616688896858673866200296506250000 = (3924457295682690498579598808783286458329 : Int) * 1854761616688896858673866200296506250000 := rfl
  have hBridge26 : ((q11EdgeS004G010082P05U ^ 2) + (q11EdgeS004G010082Y ^ 2)) = q11EdgeS004G010082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G010082P05AtanArgument_exact : q11EdgeS004G010082P05U / q11EdgeS004G010082Y = q11EdgeS004G010082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G010082P05U = N3.frac (55714957092159000677) (43066943433321302500) := rfl
  have hBridge2 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
  have hInt3 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11456357898750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55714957092159000677 : Int) * 17226777373328521 * (28640894746875000000 : Int) = (55714957092159000677 : Int) * 43066943433321302500 * (11456357898750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G010082P05U / q11EdgeS004G010082Y) = N3.frac (55714957092159000677) (28640894746875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G010082P05AtanArgument = N3.frac (55714957092159000677) (28640894746875000000) := rfl
  have hInt10 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55714957092159000677 : Int) * 28640894746875000000 = (55714957092159000677 : Int) * 28640894746875000000 := rfl
  have hBridge13 : (q11EdgeS004G010082P05U / q11EdgeS004G010082Y) = q11EdgeS004G010082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G010082P05LogK : Int := 1
def q11EdgeS004G010082P05LogDown : Rat := ((581609300959 : Rat) / 549755813888)
def q11EdgeS004G010082P05LogUp : Rat := ((1163218601919 : Rat) / 1099511627776)
def q11EdgeS004G010082P05LogY : Rat := ((31853487071 : Rat) / 1131365114847)
theorem q11EdgeS004G010082P05LogK_exact : logRed q11EdgeS004G010082P05LogArgument = q11EdgeS004G010082P05LogK := by
  have hBridge1 : q11EdgeS004G010082P05LogArgument = N3.frac (3924457295682690498579598808783286458329) (1854761616688896858673866200296506250000) := rfl
  have hInt2 : (1854761616688896858673866200296506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (504943064540370897781379852822997355769 : Int) * 3924457295682690498579598808783286458329 + (-1068400098271074396001204894619447490481 : Int) * 1854761616688896858673866200296506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G010082P05LogArgument.num = (3924457295682690498579598808783286458329 : Int) ∧ q11EdgeS004G010082P05LogArgument.den = (1854761616688896858673866200296506250000 : Nat) := N3.canonical hInt2 (504943064540370897781379852822997355769) (-1068400098271074396001204894619447490481) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3924457295682690498579598808783286458329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3924457295682690498579598808783286458329 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3924457295682690498579598808783286458329 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1854761616688896858673866200296506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1854761616688896858673866200296506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1854761616688896858673866200296506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3709523233377793717347732400593012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3924457295682690498579598808783286458329 : Int) * 1 * (3709523233377793717347732400593012500000 : Int) = (3924457295682690498579598808783286458329 : Int) * 1854761616688896858673866200296506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G010082P05LogArgument / pow2z (1 : Int)) = N3.frac (3924457295682690498579598808783286458329) (3709523233377793717347732400593012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3709523233377793717347732400593012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3709523233377793717347732400593012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3924457295682690498579598808783286458329 : Int) * 3 ≤ (4 : Int) * 3709523233377793717347732400593012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3064721046463103373652133176022190625013 rfl
  have hBridge42 : (q11EdgeS004G010082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3709523233377793717347732400593012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3709523233377793717347732400593012499999 rfl
  have hInt45 : (2 : Int) * 3709523233377793717347732400593012500000 ≤ (3924457295682690498579598808783286458329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4354325420292484061043331625163834374987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G010082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G010082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G010082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3924457295682690498579598808783286458329 : Int) - (Nat.log2 1854761616688896858673866200296506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G010082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G010082P05LogDown_exact : rdn (q11EdgeS004G010082P05LogArgument / pow2z q11EdgeS004G010082P05LogK) = q11EdgeS004G010082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P05LogArgument = N3.frac (3924457295682690498579598808783286458329) (1854761616688896858673866200296506250000) := rfl
  have hInt10 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709523233377793717347732400593012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3924457295682690498579598808783286458329 : Int) * 1 * (3709523233377793717347732400593012500000 : Int) = (3924457295682690498579598808783286458329 : Int) * 1854761616688896858673866200296506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P05LogArgument / pow2z q11EdgeS004G010082P05LogK) = N3.frac (3924457295682690498579598808783286458329) (3709523233377793717347732400593012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3709523233377793717347732400593012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1163218601918 : Int) * 3709523233377793717347732400593012500000 ≤ (3924457295682690498579598808783286458329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1417926679830356084947945450318807946304 rfl
  have hInt18 : (3924457295682690498579598808783286458329 : Int) * 1099511627776 < ((1163218601918 : Int)+1) * 3709523233377793717347732400593012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291596553547437632399786950274204553695 rfl
  have hBridge19 : (rdn (q11EdgeS004G010082P05LogArgument / pow2z q11EdgeS004G010082P05LogK)) = N3.frac (1163218601918) 1099511627776 := root129_rdn_cert (1163218601918 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P05LogDown = N3.frac (581609300959) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1163218601918 : Int) * 549755813888 = (581609300959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G010082P05LogArgument / pow2z q11EdgeS004G010082P05LogK)) = q11EdgeS004G010082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P05LogUp_exact : rup (q11EdgeS004G010082P05LogArgument / pow2z q11EdgeS004G010082P05LogK) = q11EdgeS004G010082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G010082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G010082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P05LogArgument = N3.frac (3924457295682690498579598808783286458329) (1854761616688896858673866200296506250000) := rfl
  have hInt10 : (1854761616688896858673866200296506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3709523233377793717347732400593012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3924457295682690498579598808783286458329 : Int) * 1 * (3709523233377793717347732400593012500000 : Int) = (3924457295682690498579598808783286458329 : Int) * 1854761616688896858673866200296506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P05LogArgument / pow2z q11EdgeS004G010082P05LogK) = N3.frac (3924457295682690498579598808783286458329) (3709523233377793717347732400593012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3709523233377793717347732400593012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1163218601919 : Int)-1) * 3709523233377793717347732400593012500000 < (3924457295682690498579598808783286458329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1417926679830356084947945450318807946303 rfl
  have hInt18 : (3924457295682690498579598808783286458329 : Int) * 1099511627776 ≤ (1163218601919 : Int) * 3709523233377793717347732400593012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2291596553547437632399786950274204553696 rfl
  have hBridge19 : (rup (q11EdgeS004G010082P05LogArgument / pow2z q11EdgeS004G010082P05LogK)) = N3.frac (1163218601919) 1099511627776 := root129_rup_cert (1163218601919 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G010082P05LogUp = N3.frac (1163218601919) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1163218601919 : Int) * 1099511627776 = (1163218601919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G010082P05LogArgument / pow2z q11EdgeS004G010082P05LogK)) = q11EdgeS004G010082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G010082P05LogY_exact : logCoordinate q11EdgeS004G010082P05LogDown = q11EdgeS004G010082P05LogY := by
  have hBridge1 : q11EdgeS004G010082P05LogDown = N3.frac (581609300959) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((581609300959 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (31853487071 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G010082P05LogDown - (1 : Rat)) = N3.frac (31853487071) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((581609300959 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1131365114847 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G010082P05LogDown + (1 : Rat)) = N3.frac (1131365114847) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31853487071 : Int) * 549755813888 * (1131365114847 : Int) = (31853487071 : Int) * 549755813888 * (1131365114847 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G010082P05LogDown - (1 : Rat)) / (q11EdgeS004G010082P05LogDown + (1 : Rat))) = N3.frac (31853487071) (1131365114847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G010082P05LogDown = ((q11EdgeS004G010082P05LogDown - (1 : Rat)) / (q11EdgeS004G010082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G010082P05LogDown = N3.frac (31853487071) (1131365114847) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt23 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31853487071 : Int) * 1131365114847 = (31853487071 : Int) * 1131365114847 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G010082P05LogDown = q11EdgeS004G010082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G010082P05LogH0 : Rat := ((189018937310770261485195075724549626036856135671968502935543442168656297975911698309319112300162723385890223345421639300244 : Rat) / 188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695)
def q11EdgeS004G010082P05LogH1 : Rat := ((49234590283566425990510582937243470632758271250576739550999288851422845235748989361915537667536989 : Rat) / 147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855)
def q11EdgeS004G010082P05LogH2 : Rat := ((23081039840761946524712769270133418364488977356637667658060413139918198944 : Rat) / 115339851910371839604703189334107211090861313613140444824270296926000031095)
def q11EdgeS004G010082P05LogH3 : Rat := ((18033153152195718015165765880904817743643033836215 : Rat) / 126154242005012744672868934727986027800919947218637)
def q11EdgeS004G010082P05LogH4 : Rat := ((1565443228418629086177652 : Rat) / 14079857254020420498167499)
def q11EdgeS004G010082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P05LogP1 : Rat := ((1014644638582364159041 : Rat) / 1279987023092765499833409)
def q11EdgeS004G010082P05LogP2 : Rat := ((1029503742603936387007807758051531142039681 : Rat) / 1638366779285879800946349801662156205206752561281)
def q11EdgeS004G010082P05LogP3 : Rat := ((1044580452833562294061668543397849284279254240156839147016905921 : Rat) / 2097088216552215265540057987892858383470205702057098996804914489563636929)
def q11EdgeS004G010082P05LogP4 : Rat := ((1059877956035512105073735699813408426495254920541252756920768369890309778492978581761 : Rat) / 2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961)
def q11EdgeS004G010082P05LogP5 : Rat := ((1075399485643067029549873499847894180565562756482070362390298955681989529305591118199685707608469625851201 : Rat) / 3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049)
def q11EdgeS004G010082P05LogP6 : Rat := ((1091148322441970060497015383954765623409102394196854196781624476787746875024384252365553312759928306277700709458064584164858241 : Rat) / 4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041)
theorem q11EdgeS004G010082P05LogH6_exact : hsum (q11EdgeS004G010082P05LogY ^ 2) 6 0 = q11EdgeS004G010082P05LogH6 := by
  have hBridge1 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt2 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge6 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge8 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G010082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G010082P05LogH5_exact : hsum (q11EdgeS004G010082P05LogY ^ 2) 5 1 = q11EdgeS004G010082P05LogH5 := by
  have hBridge1 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt2 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge6 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge8 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1014644638582364159041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1279987023092765499833409 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH6)) = q11EdgeS004G010082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 5 0 q11EdgeS004G010082P05LogH6 q11EdgeS004G010082P05LogH5 q11EdgeS004G010082P05LogH6_exact hBridge32
theorem q11EdgeS004G010082P05LogH4_exact : hsum (q11EdgeS004G010082P05LogY ^ 2) 4 2 = q11EdgeS004G010082P05LogH4 := by
  have hBridge1 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt2 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge6 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge8 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P05LogH4 = N3.frac (1565443228418629086177652) (14079857254020420498167499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14079857254020420498167499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1014644638582364159041 : Int) * (1 : Int) * (14079857254020420498167499 : Int) = (1014644638582364159041 : Int) * 1279987023092765499833409 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH5) = N3.frac (1014644638582364159041) (14079857254020420498167499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14079857254020420498167499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14079857254020420498167499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14079857254020420498167499 + (1014644638582364159041 : Int) * 9) * (14079857254020420498167499 : Int) = (1565443228418629086177652 : Int) * 9 * 14079857254020420498167499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH5)) = N3.frac (1565443228418629086177652) (14079857254020420498167499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14079857254020420498167499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14079857254020420498167499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1565443228418629086177652 : Int) * 14079857254020420498167499 = (1565443228418629086177652 : Int) * 14079857254020420498167499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH5)) = q11EdgeS004G010082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 4 1 q11EdgeS004G010082P05LogH5 q11EdgeS004G010082P05LogH4 q11EdgeS004G010082P05LogH5_exact hBridge32
theorem q11EdgeS004G010082P05LogH3_exact : hsum (q11EdgeS004G010082P05LogY ^ 2) 3 3 = q11EdgeS004G010082P05LogH3 := by
  have hBridge1 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt2 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge6 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge8 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P05LogH3 = N3.frac (18033153152195718015165765880904817743643033836215) (126154242005012744672868934727986027800919947218637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P05LogH4 = N3.frac (1565443228418629086177652) (14079857254020420498167499) := rfl
  have hInt19 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14079857254020420498167499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18022034572144677810409847818283718257274278174091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1014644638582364159041 : Int) * (1565443228418629086177652 : Int) * (18022034572144677810409847818283718257274278174091 : Int) = (1588368578720029250845437517299926624107951732 : Int) * 1279987023092765499833409 * 14079857254020420498167499 := rfl
  have hBridge23 : ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH4) = N3.frac (1588368578720029250845437517299926624107951732) (18022034572144677810409847818283718257274278174091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18022034572144677810409847818283718257274278174091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126154242005012744672868934727986027800919947218637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18022034572144677810409847818283718257274278174091 + (1588368578720029250845437517299926624107951732 : Int) * 7) * (126154242005012744672868934727986027800919947218637 : Int) = (18033153152195718015165765880904817743643033836215 : Int) * 7 * 18022034572144677810409847818283718257274278174091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH4)) = N3.frac (18033153152195718015165765880904817743643033836215) (126154242005012744672868934727986027800919947218637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126154242005012744672868934727986027800919947218637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126154242005012744672868934727986027800919947218637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18033153152195718015165765880904817743643033836215 : Int) * 126154242005012744672868934727986027800919947218637 = (18033153152195718015165765880904817743643033836215 : Int) * 126154242005012744672868934727986027800919947218637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH4)) = q11EdgeS004G010082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 3 2 q11EdgeS004G010082P05LogH4 q11EdgeS004G010082P05LogH3 q11EdgeS004G010082P05LogH4_exact hBridge32
theorem q11EdgeS004G010082P05LogH2_exact : hsum (q11EdgeS004G010082P05LogY ^ 2) 2 4 = q11EdgeS004G010082P05LogH2 := by
  have hBridge1 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt2 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge6 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge8 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P05LogH2 = N3.frac (23081039840761946524712769270133418364488977356637667658060413139918198944) (115339851910371839604703189334107211090861313613140444824270296926000031095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P05LogH3 = N3.frac (18033153152195718015165765880904817743643033836215) (126154242005012744672868934727986027800919947218637) := rfl
  have hInt19 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126154242005012744672868934727986027800919947218637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23067970382074367920940637866821442218172262722628088964854059385200006219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1014644638582364159041 : Int) * (18033153152195718015165765880904817743643033836215 : Int) * (23067970382074367920940637866821442218172262722628088964854059385200006219 : Int) = (2613891737515720754426280662395229263342926801915738641270750943638545 : Int) * 1279987023092765499833409 * 126154242005012744672868934727986027800919947218637 := rfl
  have hBridge23 : ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH3) = N3.frac (2613891737515720754426280662395229263342926801915738641270750943638545) (23067970382074367920940637866821442218172262722628088964854059385200006219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23067970382074367920940637866821442218172262722628088964854059385200006219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (115339851910371839604703189334107211090861313613140444824270296926000031095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23067970382074367920940637866821442218172262722628088964854059385200006219 + (2613891737515720754426280662395229263342926801915738641270750943638545 : Int) * 5) * (115339851910371839604703189334107211090861313613140444824270296926000031095 : Int) = (23081039840761946524712769270133418364488977356637667658060413139918198944 : Int) * 5 * 23067970382074367920940637866821442218172262722628088964854059385200006219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH3)) = N3.frac (23081039840761946524712769270133418364488977356637667658060413139918198944) (115339851910371839604703189334107211090861313613140444824270296926000031095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115339851910371839604703189334107211090861313613140444824270296926000031095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115339851910371839604703189334107211090861313613140444824270296926000031095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23081039840761946524712769270133418364488977356637667658060413139918198944 : Int) * 115339851910371839604703189334107211090861313613140444824270296926000031095 = (23081039840761946524712769270133418364488977356637667658060413139918198944 : Int) * 115339851910371839604703189334107211090861313613140444824270296926000031095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH3)) = q11EdgeS004G010082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 2 3 q11EdgeS004G010082P05LogH3 q11EdgeS004G010082P05LogH2 q11EdgeS004G010082P05LogH3_exact hBridge32
theorem q11EdgeS004G010082P05LogH1_exact : hsum (q11EdgeS004G010082P05LogY ^ 2) 1 5 = q11EdgeS004G010082P05LogH1 := by
  have hBridge1 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt2 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge6 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge8 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P05LogH1 = N3.frac (49234590283566425990510582937243470632758271250576739550999288851422845235748989361915537667536989) (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P05LogH2 = N3.frac (23081039840761946524712769270133418364488977356637667658060413139918198944) (115339851910371839604703189334107211090861313613140444824270296926000031095) := rfl
  have hInt19 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (115339851910371839604703189334107211090861313613140444824270296926000031095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1014644638582364159041 : Int) * (23081039840761946524712769270133418364488977356637667658060413139918198944 : Int) * (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 : Int) = (23419053327335053232399693370610610888214986028722072114089402137512740760548350467553894252704 : Int) * 1279987023092765499833409 * 115339851910371839604703189334107211090861313613140444824270296926000031095 := rfl
  have hBridge23 : ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH2) = N3.frac (23419053327335053232399693370610610888214986028722072114089402137512740760548350467553894252704) (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 + (23419053327335053232399693370610610888214986028722072114089402137512740760548350467553894252704 : Int) * 3) * (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 : Int) = (49234590283566425990510582937243470632758271250576739550999288851422845235748989361915537667536989 : Int) * 3 * 147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH2)) = N3.frac (49234590283566425990510582937243470632758271250576739550999288851422845235748989361915537667536989) (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49234590283566425990510582937243470632758271250576739550999288851422845235748989361915537667536989 : Int) * 147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 = (49234590283566425990510582937243470632758271250576739550999288851422845235748989361915537667536989 : Int) * 147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH2)) = q11EdgeS004G010082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 1 4 q11EdgeS004G010082P05LogH2 q11EdgeS004G010082P05LogH1 q11EdgeS004G010082P05LogH2_exact hBridge32
theorem q11EdgeS004G010082P05LogH0_exact : hsum (q11EdgeS004G010082P05LogY ^ 2) 0 6 = q11EdgeS004G010082P05LogH0 := by
  have hBridge1 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt2 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge6 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge8 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G010082P05LogH0 = N3.frac (189018937310770261485195075724549626036856135671968502935543442168656297975911698309319112300162723385890223345421639300244) (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G010082P05LogH1 = N3.frac (49234590283566425990510582937243470632758271250576739550999288851422845235748989361915537667536989) (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855) := rfl
  have hInt19 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1014644638582364159041 : Int) * (49234590283566425990510582937243470632758271250576739550999288851422845235748989361915537667536989 : Int) * (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 : Int) = (49955613064020034414312753253754039056497124528261693976023046289762753372304470031999095282771029842141519244746267549 : Int) * 1279987023092765499833409 * 147633513690717272811834549731618580065610168793644052436655598347855997484965323034343951319852855 := rfl
  have hBridge23 : ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH1) = N3.frac (49955613064020034414312753253754039056497124528261693976023046289762753372304470031999095282771029842141519244746267549) (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 + (49955613064020034414312753253754039056497124528261693976023046289762753372304470031999095282771029842141519244746267549 : Int) * 1) * (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 : Int) = (189018937310770261485195075724549626036856135671968502935543442168656297975911698309319112300162723385890223345421639300244 : Int) * 1 * 188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH1)) = N3.frac (189018937310770261485195075724549626036856135671968502935543442168656297975911698309319112300162723385890223345421639300244) (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189018937310770261485195075724549626036856135671968502935543442168656297975911698309319112300162723385890223345421639300244 : Int) * 188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 = (189018937310770261485195075724549626036856135671968502935543442168656297975911698309319112300162723385890223345421639300244 : Int) * 188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G010082P05LogY ^ 2) * q11EdgeS004G010082P05LogH1)) = q11EdgeS004G010082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 0 5 q11EdgeS004G010082P05LogH1 q11EdgeS004G010082P05LogH0 q11EdgeS004G010082P05LogH1_exact hBridge32
theorem q11EdgeS004G010082P05LogP0_exact : (q11EdgeS004G010082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P05LogP0 := by
  have hBridge1 : q11EdgeS004G010082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G010082P05LogP1_exact : (q11EdgeS004G010082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P05LogP1 := by
  have hBridge1 : q11EdgeS004G010082P05LogP1 = N3.frac (1014644638582364159041) (1279987023092765499833409) := rfl
  have hBridge2 : q11EdgeS004G010082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt4 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge8 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge10 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1014644638582364159041 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1 * 1279987023092765499833409 := rfl
  have hBridge15 : (q11EdgeS004G010082P05LogP0 * (q11EdgeS004G010082P05LogY ^ 2)) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1014644638582364159041 : Int) * 1279987023092765499833409 = (1014644638582364159041 : Int) * 1279987023092765499833409 := rfl
  have hBridge19 : (q11EdgeS004G010082P05LogP0 * (q11EdgeS004G010082P05LogY ^ 2)) = q11EdgeS004G010082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 0 q11EdgeS004G010082P05LogP0 q11EdgeS004G010082P05LogP1 q11EdgeS004G010082P05LogP0_exact hBridge19
theorem q11EdgeS004G010082P05LogP2_exact : (q11EdgeS004G010082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P05LogP2 := by
  have hBridge1 : q11EdgeS004G010082P05LogP2 = N3.frac (1029503742603936387007807758051531142039681) (1638366779285879800946349801662156205206752561281) := rfl
  have hBridge2 : q11EdgeS004G010082P05LogP1 = N3.frac (1014644638582364159041) (1279987023092765499833409) := rfl
  have hBridge3 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt4 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge8 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge10 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge9.trans hBridge8
  have hInt11 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1638366779285879800946349801662156205206752561281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1014644638582364159041 : Int) * (1014644638582364159041 : Int) * (1638366779285879800946349801662156205206752561281 : Int) = (1029503742603936387007807758051531142039681 : Int) * 1279987023092765499833409 * 1279987023092765499833409 := rfl
  have hBridge15 : (q11EdgeS004G010082P05LogP1 * (q11EdgeS004G010082P05LogY ^ 2)) = N3.frac (1029503742603936387007807758051531142039681) (1638366779285879800946349801662156205206752561281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1638366779285879800946349801662156205206752561281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1638366779285879800946349801662156205206752561281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029503742603936387007807758051531142039681 : Int) * 1638366779285879800946349801662156205206752561281 = (1029503742603936387007807758051531142039681 : Int) * 1638366779285879800946349801662156205206752561281 := rfl
  have hBridge19 : (q11EdgeS004G010082P05LogP1 * (q11EdgeS004G010082P05LogY ^ 2)) = q11EdgeS004G010082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 1 q11EdgeS004G010082P05LogP1 q11EdgeS004G010082P05LogP2 q11EdgeS004G010082P05LogP1_exact hBridge19
theorem q11EdgeS004G010082P05LogP3_exact : (q11EdgeS004G010082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P05LogP3 := by
  have hBridge1 : q11EdgeS004G010082P05LogP3 = N3.frac (1044580452833562294061668543397849284279254240156839147016905921) (2097088216552215265540057987892858383470205702057098996804914489563636929) := rfl
  have hBridge2 : q11EdgeS004G010082P05LogP2 = N3.frac (1029503742603936387007807758051531142039681) (1638366779285879800946349801662156205206752561281) := rfl
  have hBridge3 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt4 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge8 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge10 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge9.trans hBridge8
  have hInt11 : (1638366779285879800946349801662156205206752561281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2097088216552215265540057987892858383470205702057098996804914489563636929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1029503742603936387007807758051531142039681 : Int) * (1014644638582364159041 : Int) * (2097088216552215265540057987892858383470205702057098996804914489563636929 : Int) = (1044580452833562294061668543397849284279254240156839147016905921 : Int) * 1638366779285879800946349801662156205206752561281 * 1279987023092765499833409 := rfl
  have hBridge15 : (q11EdgeS004G010082P05LogP2 * (q11EdgeS004G010082P05LogY ^ 2)) = N3.frac (1044580452833562294061668543397849284279254240156839147016905921) (2097088216552215265540057987892858383470205702057098996804914489563636929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2097088216552215265540057987892858383470205702057098996804914489563636929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097088216552215265540057987892858383470205702057098996804914489563636929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1044580452833562294061668543397849284279254240156839147016905921 : Int) * 2097088216552215265540057987892858383470205702057098996804914489563636929 = (1044580452833562294061668543397849284279254240156839147016905921 : Int) * 2097088216552215265540057987892858383470205702057098996804914489563636929 := rfl
  have hBridge19 : (q11EdgeS004G010082P05LogP2 * (q11EdgeS004G010082P05LogY ^ 2)) = q11EdgeS004G010082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 2 q11EdgeS004G010082P05LogP2 q11EdgeS004G010082P05LogP3 q11EdgeS004G010082P05LogP2_exact hBridge19
theorem q11EdgeS004G010082P05LogP4_exact : (q11EdgeS004G010082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P05LogP4 := by
  have hBridge1 : q11EdgeS004G010082P05LogP4 = N3.frac (1059877956035512105073735699813408426495254920541252756920768369890309778492978581761) (2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961) := rfl
  have hBridge2 : q11EdgeS004G010082P05LogP3 = N3.frac (1044580452833562294061668543397849284279254240156839147016905921) (2097088216552215265540057987892858383470205702057098996804914489563636929) := rfl
  have hBridge3 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt4 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge8 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge10 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge9.trans hBridge8
  have hInt11 : (2097088216552215265540057987892858383470205702057098996804914489563636929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1044580452833562294061668543397849284279254240156839147016905921 : Int) * (1014644638582364159041 : Int) * (2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961 : Int) = (1059877956035512105073735699813408426495254920541252756920768369890309778492978581761 : Int) * 2097088216552215265540057987892858383470205702057098996804914489563636929 * 1279987023092765499833409 := rfl
  have hBridge15 : (q11EdgeS004G010082P05LogP3 * (q11EdgeS004G010082P05LogY ^ 2)) = N3.frac (1059877956035512105073735699813408426495254920541252756920768369890309778492978581761) (2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1059877956035512105073735699813408426495254920541252756920768369890309778492978581761 : Int) * 2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961 = (1059877956035512105073735699813408426495254920541252756920768369890309778492978581761 : Int) * 2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961 := rfl
  have hBridge19 : (q11EdgeS004G010082P05LogP3 * (q11EdgeS004G010082P05LogY ^ 2)) = q11EdgeS004G010082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 3 q11EdgeS004G010082P05LogP3 q11EdgeS004G010082P05LogP4 q11EdgeS004G010082P05LogP3_exact hBridge19
theorem q11EdgeS004G010082P05LogP5_exact : (q11EdgeS004G010082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P05LogP5 := by
  have hBridge1 : q11EdgeS004G010082P05LogP5 = N3.frac (1075399485643067029549873499847894180565562756482070362390298955681989529305591118199685707608469625851201) (3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049) := rfl
  have hBridge2 : q11EdgeS004G010082P05LogP4 = N3.frac (1059877956035512105073735699813408426495254920541252756920768369890309778492978581761) (2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961) := rfl
  have hBridge3 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt4 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge8 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge10 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge9.trans hBridge8
  have hInt11 : (2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1059877956035512105073735699813408426495254920541252756920768369890309778492978581761 : Int) * (1014644638582364159041 : Int) * (3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049 : Int) = (1075399485643067029549873499847894180565562756482070362390298955681989529305591118199685707608469625851201 : Int) * 2684245703467586778396991813302156001192912159884437317030101788142836317908460418806253660360961 * 1279987023092765499833409 := rfl
  have hBridge15 : (q11EdgeS004G010082P05LogP4 * (q11EdgeS004G010082P05LogY ^ 2)) = N3.frac (1075399485643067029549873499847894180565562756482070362390298955681989529305591118199685707608469625851201) (3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1075399485643067029549873499847894180565562756482070362390298955681989529305591118199685707608469625851201 : Int) * 3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049 = (1075399485643067029549873499847894180565562756482070362390298955681989529305591118199685707608469625851201 : Int) * 3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049 := rfl
  have hBridge19 : (q11EdgeS004G010082P05LogP4 * (q11EdgeS004G010082P05LogY ^ 2)) = q11EdgeS004G010082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 4 q11EdgeS004G010082P05LogP4 q11EdgeS004G010082P05LogP5 q11EdgeS004G010082P05LogP4_exact hBridge19
theorem q11EdgeS004G010082P05LogP6_exact : (q11EdgeS004G010082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P05LogP6 := by
  have hBridge1 : q11EdgeS004G010082P05LogP6 = N3.frac (1091148322441970060497015383954765623409102394196854196781624476787746875024384252365553312759928306277700709458064584164858241) (4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041) := rfl
  have hBridge2 : q11EdgeS004G010082P05LogP5 = N3.frac (1075399485643067029549873499847894180565562756482070362390298955681989529305591118199685707608469625851201) (3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049) := rfl
  have hBridge3 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hInt4 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge8 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge10 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge9.trans hBridge8
  have hInt11 : (3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1075399485643067029549873499847894180565562756482070362390298955681989529305591118199685707608469625851201 : Int) * (1014644638582364159041 : Int) * (4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041 : Int) = (1091148322441970060497015383954765623409102394196854196781624476787746875024384252365553312759928306277700709458064584164858241 : Int) * 3435799667231022571832377508569015854505447973589822568028498529497573367682534433441583876452362770109965124112307146049 * 1279987023092765499833409 := rfl
  have hBridge15 : (q11EdgeS004G010082P05LogP5 * (q11EdgeS004G010082P05LogY ^ 2)) = N3.frac (1091148322441970060497015383954765623409102394196854196781624476787746875024384252365553312759928306277700709458064584164858241) (4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1091148322441970060497015383954765623409102394196854196781624476787746875024384252365553312759928306277700709458064584164858241 : Int) * 4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041 = (1091148322441970060497015383954765623409102394196854196781624476787746875024384252365553312759928306277700709458064584164858241 : Int) * 4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041 := rfl
  have hBridge19 : (q11EdgeS004G010082P05LogP5 * (q11EdgeS004G010082P05LogY ^ 2)) = q11EdgeS004G010082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05LogY ^ 2) 5 q11EdgeS004G010082P05LogP5 q11EdgeS004G010082P05LogP6 q11EdgeS004G010082P05LogP5_exact hBridge19
def q11EdgeS004G010082P05LogPositive : QI := ⟨((412026530951 : Rat) / 549755813888), ((51503316369 : Rat) / 68719476736)⟩
theorem q11EdgeS004G010082P05LogPositive_exact : logPos q11EdgeS004G010082P05LogArgument q11EdgeS004G010082P05LogK = q11EdgeS004G010082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G010082P05LogArgument q11EdgeS004G010082P05LogK q11EdgeS004G010082P05LogDown q11EdgeS004G010082P05LogUp q11EdgeS004G010082P05LogY q11EdgeS004G010082P05LogH0 q11EdgeS004G010082P05LogP6 q11EdgeS004G010082P05LogPositive
    q11EdgeS004G010082P05LogDown_exact q11EdgeS004G010082P05LogUp_exact q11EdgeS004G010082P05LogY_exact q11EdgeS004G010082P05LogH0_exact q11EdgeS004G010082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P05LogDown = N3.frac (581609300959) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G010082P05LogUp = N3.frac (1163218601919) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G010082P05LogY = N3.frac (31853487071) (1131365114847) := rfl
  have hBridge7 : q11EdgeS004G010082P05LogH0 = N3.frac (189018937310770261485195075724549626036856135671968502935543442168656297975911698309319112300162723385890223345421639300244) (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695) := rfl
  have hBridge8 : q11EdgeS004G010082P05LogP6 = N3.frac (1091148322441970060497015383954765623409102394196854196781624476787746875024384252365553312759928306277700709458064584164858241) (4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (581609300959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581609300958 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G010082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1131365114847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131365114846 rfl
  have hInt15 : (0 : Int) * 1131365114847 ≤ (31853487071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31853487071 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G010082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31853487071 : Int) * (189018937310770261485195075724549626036856135671968502935543442168656297975911698309319112300162723385890223345421639300244 : Int) * (213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665 : Int) = (6020912275802780033269950602504807470262881887114070605376558581478129589018426751533548902466430380568603573158690554493947741145324 : Int) * 1131365114847 * 188968981697706241450780762971295871997799638547440241241567419122366535222539393839287113204879952356048081826176893032695 := rfl
  have hBridge21 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0) = N3.frac (6020912275802780033269950602504807470262881887114070605376558581478129589018426751533548902466430380568603573158690554493947741145324) (213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6020912275802780033269950602504807470262881887114070605376558581478129589018426751533548902466430380568603573158690554493947741145324 : Int) * (213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665 : Int) = (12041824551605560066539901205009614940525763774228141210753117162956259178036853503067097804932860761137207146317381108987895482290648 : Int) * 1 * 213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0)) = N3.frac (12041824551605560066539901205009614940525763774228141210753117162956259178036853503067097804932860761137207146317381108987895482290648) (213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4975493729832776897591776066229257351582476673934614381688953960267850626217171324943873176650922641013896821622795062251194849468497618694909109835254405727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31853487071 : Int) * (1091148322441970060497015383954765623409102394196854196781624476787746875024384252365553312759928306277700709458064584164858241 : Int) * (4975493729832776897591776066229257351582476673934614381688953960267850626217171324943873176650922641013896821622795062251194849468497618694909109835254405727 : Int) = (34756878981448632469810767366891227634097098057264640586055565081735634694809876592462153613759595630903667684329987648378303312241302111 : Int) * 1131365114847 * 4397778988002150908423674664229044728155260927717723825725142413997622169531723202268108493514883778718662400834897945018336750692815149732551041 := rfl
  have hBridge31 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) = N3.frac (34756878981448632469810767366891227634097098057264640586055565081735634694809876592462153613759595630903667684329987648378303312241302111) (4975493729832776897591776066229257351582476673934614381688953960267850626217171324943873176650922641013896821622795062251194849468497618694909109835254405727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1131365114847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (31853487071 : Int) * (31853487071 : Int) * (1279987023092765499833409 : Int) = (1014644638582364159041 : Int) * 1131365114847 * 1131365114847 := rfl
  have hBridge36 : (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) = N3.frac (1014644638582364159041) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G010082P05LogY ^ 2) = (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogY) := pow_two q11EdgeS004G010082P05LogY
  have hBridge38 : (q11EdgeS004G010082P05LogY ^ 2) = N3.frac (1014644638582364159041) (1279987023092765499833409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1279987023092765499833409 - (1014644638582364159041 : Int) * 1) * (1279987023092765499833409 : Int) = (1278972378454183135674368 : Int) * 1 * 1279987023092765499833409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2)) = N3.frac (1278972378454183135674368) (1279987023092765499833409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4975493729832776897591776066229257351582476673934614381688953960267850626217171324943873176650922641013896821622795062251194849468497618694909109835254405727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1279987023092765499833409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4971549660130353732212343532218472552159256254838281071849781381271775093280659903200857197973262039923512586135404707180581416315568623101527036937952559104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1278972378454183135674368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (34756878981448632469810767366891227634097098057264640586055565081735634694809876592462153613759595630903667684329987648378303312241302111 : Int) * 1279987023092765499833409 * (4971549660130353732212343532218472552159256254838281071849781381271775093280659903200857197973262039923512586135404707180581416315568623101527036937952559104 : Int) = (34756878981448632469810767366891227634097098057264640586055565081735634694809876592462153613759595630903667684329987648378303312241302111 : Int) * 4975493729832776897591776066229257351582476673934614381688953960267850626217171324943873176650922641013896821622795062251194849468497618694909109835254405727 * (1278972378454183135674368 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2))) = N3.frac (34756878981448632469810767366891227634097098057264640586055565081735634694809876592462153613759595630903667684329987648378303312241302111) (4971549660130353732212343532218472552159256254838281071849781381271775093280659903200857197973262039923512586135404707180581416315568623101527036937952559104) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4971549660130353732212343532218472552159256254838281071849781381271775093280659903200857197973262039923512586135404707180581416315568623101527036937952559104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2485774830065176866106171766109236276079628127419140535924890690635887546640329951600428598986631019961756293067702353590290708157784311550763518468976279552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (34756878981448632469810767366891227634097098057264640586055565081735634694809876592462153613759595630903667684329987648378303312241302111 : Int) * (2485774830065176866106171766109236276079628127419140535924890690635887546640329951600428598986631019961756293067702353590290708157784311550763518468976279552 : Int) = (34756878981448632469810767366891227634097098057264640586055565081735634694809876592462153613759595630903667684329987648378303312241302111 : Int) * 1 * 4971549660130353732212343532218472552159256254838281071849781381271775093280659903200857197973262039923512586135404707180581416315568623101527036937952559104 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2)))) = N3.frac (34756878981448632469810767366891227634097098057264640586055565081735634694809876592462153613759595630903667684329987648378303312241302111) (2485774830065176866106171766109236276079628127419140535924890690635887546640329951600428598986631019961756293067702353590290708157784311550763518468976279552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G010082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G010082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G010082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G010082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1163218601919 : Int) * 549755813888 - (581609300959 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G010082P05LogUp - q11EdgeS004G010082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1163218601918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (581609300959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1163218601918 : Int) = (1 : Int) * 1099511627776 * (581609300959 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G010082P05LogUp - q11EdgeS004G010082P05LogDown) / q11EdgeS004G010082P05LogDown) = N3.frac (1) (1163218601918) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2485774830065176866106171766109236276079628127419140535924890690635887546640329951600428598986631019961756293067702353590290708157784311550763518468976279552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (45572538551194909211946482378669331728126515669350909825289662661657938355072715779341190981421568699298865372907876482488662982892712378430664505264565125120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((12041824551605560066539901205009614940525763774228141210753117162956259178036853503067097804932860761137207146317381108987895482290648 : Int) * 2485774830065176866106171766109236276079628127419140535924890690635887546640329951600428598986631019961756293067702353590290708157784311550763518468976279552 - (34756878981448632469810767366891227634097098057264640586055565081735634694809876592462153613759595630903667684329987648378303312241302111 : Int) * 213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665) * (45572538551194909211946482378669331728126515669350909825289662661657938355072715779341190981421568699298865372907876482488662982892712378430664505264565125120 : Int) = (2566860164615823417764987113627650404083884161480589964424480047956816573759824252294370735939596342066014114703220948820088396473681171550730537679386079709 : Int) * 213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665 * 2485774830065176866106171766109236276079628127419140535924890690635887546640329951600428598986631019961756293067702353590290708157784311550763518468976279552 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2))))) = N3.frac (2566860164615823417764987113627650404083884161480589964424480047956816573759824252294370735939596342066014114703220948820088396473681171550730537679386079709) (45572538551194909211946482378669331728126515669350909825289662661657938355072715779341190981421568699298865372907876482488662982892712378430664505264565125120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G010082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (45572538551194909211946482378669331728126515669350909825289662661657938355072715779341190981421568699298865372907876482488662982892712378430664505264565125120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4346135954970827981180809247843678639233256880698290808228460565725129924304267480787390802518994207315336739817416809319368646897574651568476152922112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2566860164615823417764987113627650404083884161480589964424480047956816573759824252294370735939596342066014114703220948820088396473681171550730537679386079709 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 45572538551194909211946482378669331728126515669350909825289662661657938355072715779341190981421568699298865372907876482488662982892712378430664505264565125120) * (4346135954970827981180809247843678639233256880698290808228460565725129924304267480787390802518994207315336739817416809319368646897574651568476152922112000000000000000000000 : Int) = (3257306744798277813753958513172205596188358525862827556462773940153941749565689274228260361781224303976696091554678853477034808259933946167138335750995539035183077433706829 : Int) * 45572538551194909211946482378669331728126515669350909825289662661657938355072715779341190981421568699298865372907876482488662982892712378430664505264565125120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2))))) + ((q11EdgeS004G010082P05LogK : Rat) * L2.lo)) = N3.frac (3257306744798277813753958513172205596188358525862827556462773940153941749565689274228260361781224303976696091554678853477034808259933946167138335750995539035183077433706829) (4346135954970827981180809247843678639233256880698290808228460565725129924304267480787390802518994207315336739817416809319368646897574651568476152922112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2485774830065176866106171766109236276079628127419140535924890690635887546640329951600428598986631019961756293067702353590290708157784311550763518468976279552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((12041824551605560066539901205009614940525763774228141210753117162956259178036853503067097804932860761137207146317381108987895482290648 : Int) * 2485774830065176866106171766109236276079628127419140535924890690635887546640329951600428598986631019961756293067702353590290708157784311550763518468976279552 + (34756878981448632469810767366891227634097098057264640586055565081735634694809876592462153613759595630903667684329987648378303312241302111 : Int) * 213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665) * (136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360 : Int) = (7700580493847470257118218028842300783930836894799804933024120930169560185745584915874032024247875451368879241623218365859668634697342155973804977384701471337 : Int) * 213792913680946062895431289796838439187207599396519816790135309005669599068477752013966829091646097538148226330326674076872612800922665 * 2485774830065176866106171766109236276079628127419140535924890690635887546640329951600428598986631019961756293067702353590290708157784311550763518468976279552 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2))))) = N3.frac (7700580493847470257118218028842300783930836894799804933024120930169560185745584915874032024247875451368879241623218365859668634697342155973804977384701471337) (136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1163218601918 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7700580493847470257118218028842300783930836894799804933024120930169560185745584915874032024247875451368879241623218365859668634697342155973804977384701471337 : Int) * 1163218601918 + (1 : Int) * 136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360) * (136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360 : Int) = (7700580493965004154382373461607207850489879401104411840028373339683741670237643182316341657451534416639591737716962077154281006941389370301873304399122442857 : Int) * 136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360 * 1163218601918 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2))))) + ((q11EdgeS004G010082P05LogUp - q11EdgeS004G010082P05LogDown) / q11EdgeS004G010082P05LogDown)) = N3.frac (7700580493965004154382373461607207850489879401104411840028373339683741670237643182316341657451534416639591737716962077154281006941389370301873304399122442857) (136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G010082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (13038407864912483943542427743531035917699770642094872424685381697175389772912802442362172407556982621946010219452250427958105940692723954705428458766336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7700580493965004154382373461607207850489879401104411840028373339683741670237643182316341657451534416639591737716962077154281006941389370301873304399122442857 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360) * (13038407864912483943542427743531035917699770642094872424685381697175389772912802442362172407556982621946010219452250427958105940692723954705428458766336000000000000000000000 : Int) = (9771920234406042347552323703157386877321070981240545079927883353705132808514767199117028558554767151906930484151147073812291140252888146513151655842086724381063071404418073 : Int) * 136717615653584727635839447136007995184379547008052729475868987984973815065218147338023572944264706097896596118723629447465988948678137135291993515793695375360 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2))))) + ((q11EdgeS004G010082P05LogUp - q11EdgeS004G010082P05LogDown) / q11EdgeS004G010082P05LogDown)) + ((q11EdgeS004G010082P05LogK : Rat) * L2.hi)) = N3.frac (9771920234406042347552323703157386877321070981240545079927883353705132808514767199117028558554767151906930484151147073812291140252888146513151655842086724381063071404418073) (13038407864912483943542427743531035917699770642094872424685381697175389772912802442362172407556982621946010219452250427958105940692723954705428458766336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4346135954970827981180809247843678639233256880698290808228460565725129924304267480787390802518994207315336739817416809319368646897574651568476152922112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (824053061902 : Int) * 4346135954970827981180809247843678639233256880698290808228460565725129924304267480787390802518994207315336739817416809319368646897574651568476152922112000000000000000000000 ≤ (3257306744798277813753958513172205596188358525862827556462773940153941749565689274228260361781224303976696091554678853477034808259933946167138335750995539035183077433706829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2814664781898391813763538749720465745789257117687898161317272057959250318081247873562402207985141905005430547670917394246958669845867065612742416511670003304048283357282304 rfl
  have hInt114 : (3257306744798277813753958513172205596188358525862827556462773940153941749565689274228260361781224303976696091554678853477034808259933946167138335750995539035183077433706829 : Int) * 1099511627776 < ((824053061902 : Int)+1) * 4346135954970827981180809247843678639233256880698290808228460565725129924304267480787390802518994207315336739817416809319368646897574651568476152922112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1531471173072436167417270498123212893443999763010392646911188507765879606223019607224988594533852302309906192146499415072409977051707585955733736410441996695951716642717695 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2))))) + ((q11EdgeS004G010082P05LogK : Rat) * L2.lo))) = N3.frac (824053061902) 1099511627776 := root129_rdn_cert (824053061902 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (13038407864912483943542427743531035917699770642094872424685381697175389772912802442362172407556982621946010219452250427958105940692723954705428458766336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((824053061904 : Int)-1) * 13038407864912483943542427743531035917699770642094872424685381697175389772912802442362172407556982621946010219452250427958105940692723954705428458766336000000000000000000000 < (9771920234406042347552323703157386877321070981240545079927883353705132808514767199117028558554767151906930484151147073812291140252888146513151655842086724381063071404418073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7729909281781997742961327311906862468321316862864501920929866230067492377771531826718215675473793390547552082112136859182862509367549844969151512285115749193833842263195647 rfl
  have hInt118 : (9771920234406042347552323703157386877321070981240545079927883353705132808514767199117028558554767151906930484151147073812291140252888146513151655842086724381063071404418073 : Int) * 1099511627776 ≤ (824053061904 : Int) * 13038407864912483943542427743531035917699770642094872424685381697175389772912802442362172407556982621946010219452250427958105940692723954705428458766336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5308498583130486200581100431624173449378453779230370503755515467107897395141270615643956732083189231398458137340113568775243431325174109736276946481220250806166157736804352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2))))) + ((q11EdgeS004G010082P05LogUp - q11EdgeS004G010082P05LogDown) / q11EdgeS004G010082P05LogDown)) + ((q11EdgeS004G010082P05LogK : Rat) * L2.hi))) = N3.frac (824053061904) 1099511627776 := root129_rup_cert (824053061904 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G010082P05LogPositive.lo = N3.frac (412026530951) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G010082P05LogPositive.hi = N3.frac (51503316369) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (824053061902 : Int) * 549755813888 = (412026530951 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2))))) + ((q11EdgeS004G010082P05LogK : Rat) * L2.lo))) = q11EdgeS004G010082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (824053061904 : Int) * 68719476736 = (51503316369 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G010082P05LogY * q11EdgeS004G010082P05LogP6) / ((1 : Rat) - (q11EdgeS004G010082P05LogY ^ 2))))) + ((q11EdgeS004G010082P05LogUp - q11EdgeS004G010082P05LogDown) / q11EdgeS004G010082P05LogDown)) + ((q11EdgeS004G010082P05LogK : Rat) * L2.hi))) = q11EdgeS004G010082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G010082P05LogValue : QI := ⟨((412026530951 : Rat) / 549755813888), ((51503316369 : Rat) / 68719476736)⟩
theorem q11EdgeS004G010082P05LogValue_exact : logI q11EdgeS004G010082P05LogArgument = q11EdgeS004G010082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G010082P05LogArgument q11EdgeS004G010082P05LogK q11EdgeS004G010082P05LogPositive q11EdgeS004G010082P05LogValue q11EdgeS004G010082P05LogK_exact q11EdgeS004G010082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P05LogArgument = N3.frac (3924457295682690498579598808783286458329) (1854761616688896858673866200296506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1854761616688896858673866200296506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1854761616688896858673866200296506249999 rfl
  have hInt7 : (0 : Int) * 1854761616688896858673866200296506250000 < (3924457295682690498579598808783286458329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3924457295682690498579598808783286458328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G010082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P05LogPositive.lo = N3.frac (412026530951) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G010082P05LogPositive.hi = N3.frac (51503316369) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G010082P05LogValue.lo = N3.frac (412026530951) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G010082P05LogValue.hi = N3.frac (51503316369) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (412026530951 : Int) * 549755813888 = (412026530951 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G010082P05LogPositive.lo = q11EdgeS004G010082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51503316369 : Int) * 68719476736 = (51503316369 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G010082P05LogPositive.hi = q11EdgeS004G010082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G010082P05AtanMagnitude : Rat := ((55714957092159000677 : Rat) / 28640894746875000000)
def q11EdgeS004G010082P05AtanReduced : Rat := ((28640894746875000000 : Rat) / 55714957092159000677)
def q11EdgeS004G010082P05AtanRatio : Rat := ((1566832401590999323 : Rat) / 140070808931193001354)
def q11EdgeS004G010082P05AtanDown : Rat := ((12299139681 : Rat) / 1099511627776)
def q11EdgeS004G010082P05AtanUp : Rat := ((6149569841 : Rat) / 549755813888)
def q11EdgeS004G010082P05AtanIndex : Nat := 2
theorem q11EdgeS004G010082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G010082P05AtanArgument = q11EdgeS004G010082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G010082P05AtanArgument = N3.frac (55714957092159000677) (28640894746875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28640894746875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28640894746874999999 rfl
  have hInt5 : (0 : Int) * 28640894746875000000 ≤ (55714957092159000677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55714957092159000677 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G010082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G010082P05AtanMagnitude = N3.frac (55714957092159000677) (28640894746875000000) := rfl
  have hInt8 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55714957092159000677 : Int) * 28640894746875000000 = (55714957092159000677 : Int) * 28640894746875000000 := rfl
  have hBridge11 : q11EdgeS004G010082P05AtanArgument = q11EdgeS004G010082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G010082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G010082P05AtanMagnitude = q11EdgeS004G010082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G010082P05AtanMagnitude = N3.frac (55714957092159000677) (28640894746875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28640894746875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28640894746874999999 rfl
  have hInt5 : (1 : Int) * 28640894746875000000 < (55714957092159000677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27074062345284000676 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G010082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (28640894746875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55714957092159000677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55714957092159000677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 28640894746875000000 * (55714957092159000677 : Int) = (28640894746875000000 : Int) * 1 * (55714957092159000677 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G010082P05AtanMagnitude) = N3.frac (28640894746875000000) (55714957092159000677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G010082P05AtanReduced = N3.frac (28640894746875000000) (55714957092159000677) := rfl
  have hInt14 : (55714957092159000677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (55714957092159000677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (28640894746875000000 : Int) * 55714957092159000677 = (28640894746875000000 : Int) * 55714957092159000677 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G010082P05AtanMagnitude) = q11EdgeS004G010082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G010082P05AtanIndex_exact : atIdx q11EdgeS004G010082P05AtanReduced = q11EdgeS004G010082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G010082P05AtanReduced = N3.frac (28640894746875000000) (55714957092159000677) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (55714957092159000677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55714957092159000676 rfl
  have hInt12 : (1 : Int) * 55714957092159000677 ≤ (28640894746875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173412200882840999323 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (55714957092159000677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55714957092159000676 rfl
  have hInt24 : (3 : Int) * 55714957092159000677 ≤ (28640894746875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61982286698522997969 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G010082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (55714957092159000677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55714957092159000676 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (28640894746875000000 : Int) * 8 < (5 : Int) * 55714957092159000677 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49447627485795003384 rfl
  have hBridge37 : q11EdgeS004G010082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G010082P05AtanIndex]
theorem q11EdgeS004G010082P05AtanRatio_exact : (q11EdgeS004G010082P05AtanReduced - (q11EdgeS004G010082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G010082P05AtanReduced * ((q11EdgeS004G010082P05AtanIndex : Rat) / 4)) = q11EdgeS004G010082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G010082P05AtanReduced = N3.frac (28640894746875000000) (55714957092159000677) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G010082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G010082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G010082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G010082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (55714957092159000677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111429914184318001354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((28640894746875000000 : Int) * 2 - (1 : Int) * 55714957092159000677) * (111429914184318001354 : Int) = (1566832401590999323 : Int) * 55714957092159000677 * 2 := rfl
  have hBridge16 : (q11EdgeS004G010082P05AtanReduced - ((q11EdgeS004G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1566832401590999323) (111429914184318001354) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (55714957092159000677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55714957092159000677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28640894746875000000 : Int) * (1 : Int) * (55714957092159000677 : Int) = (14320447373437500000 : Int) * 55714957092159000677 * 2 := rfl
  have hBridge22 : (q11EdgeS004G010082P05AtanReduced * ((q11EdgeS004G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (14320447373437500000) (55714957092159000677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (55714957092159000677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55714957092159000677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 55714957092159000677 + (14320447373437500000 : Int) * 1) * (55714957092159000677 : Int) = (70035404465596500677 : Int) * 1 * 55714957092159000677 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G010082P05AtanReduced * ((q11EdgeS004G010082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (70035404465596500677) (55714957092159000677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (111429914184318001354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (55714957092159000677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140070808931193001354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70035404465596500677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1566832401590999323 : Int) * 55714957092159000677 * (140070808931193001354 : Int) = (1566832401590999323 : Int) * 111429914184318001354 * (70035404465596500677 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P05AtanReduced - ((q11EdgeS004G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P05AtanReduced * ((q11EdgeS004G010082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1566832401590999323) (140070808931193001354) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G010082P05AtanRatio = N3.frac (1566832401590999323) (140070808931193001354) := rfl
  have hInt35 : (140070808931193001354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (140070808931193001354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1566832401590999323 : Int) * 140070808931193001354 = (1566832401590999323 : Int) * 140070808931193001354 := rfl
  have hBridge38 : ((q11EdgeS004G010082P05AtanReduced - ((q11EdgeS004G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G010082P05AtanReduced * ((q11EdgeS004G010082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G010082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G010082P05AtanDown_exact : rdn q11EdgeS004G010082P05AtanRatio = q11EdgeS004G010082P05AtanDown := by
  have hBridge1 : q11EdgeS004G010082P05AtanRatio = N3.frac (1566832401590999323) (140070808931193001354) := rfl
  have hInt2 : 0 < (140070808931193001354 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12299139681 : Int) * 140070808931193001354 ≤ (1566832401590999323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50093956199775867574 rfl
  have hInt4 : (1566832401590999323 : Int) * 1099511627776 < ((12299139681 : Int)+1) * 140070808931193001354 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89976852731417133779 rfl
  have hBridge5 : (rdn q11EdgeS004G010082P05AtanRatio) = N3.frac (12299139681) 1099511627776 := root129_rdn_cert (12299139681 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12299139681 : Int) * 1099511627776 = (12299139681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G010082P05AtanRatio) = q11EdgeS004G010082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G010082P05AtanUp_exact : rup q11EdgeS004G010082P05AtanRatio = q11EdgeS004G010082P05AtanUp := by
  have hBridge1 : q11EdgeS004G010082P05AtanRatio = N3.frac (1566832401590999323) (140070808931193001354) := rfl
  have hInt2 : 0 < (140070808931193001354 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12299139682 : Int)-1) * 140070808931193001354 < (1566832401590999323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50093956199775867573 rfl
  have hInt4 : (1566832401590999323 : Int) * 1099511627776 ≤ (12299139682 : Int) * 140070808931193001354 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89976852731417133780 rfl
  have hBridge5 : (rup q11EdgeS004G010082P05AtanRatio) = N3.frac (12299139682) 1099511627776 := root129_rup_cert (12299139682 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G010082P05AtanUp = N3.frac (6149569841) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12299139682 : Int) * 549755813888 = (6149569841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G010082P05AtanRatio) = q11EdgeS004G010082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G010082P05AtanH0 : Rat := ((994124740614350165527237528687336286951803231791738165722792625424598037890109849603473571837550372587922068246509285913757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G010082P05AtanH1 : Rat := ((822293275231014213405509292129476687228158247593521825201585548589856752601794988975227404794526569 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G010082P05AtanH2 : Rat := ((136035065790270462121579843988593020165473122721346510954970221634744174877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G010082P05AtanH3 : Rat := ((16074953592393320395081022394320352205312228477575 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G010082P05AtanH4 : Rat := ((13296822596228886182732087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G010082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G010082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G010082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G010082P05AtanP1 : Rat := ((151268836892748781761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G010082P05AtanP2 : Rat := ((22882261014885034911809387727749606261121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G010082P05AtanP3 : Rat := ((3461373009197948549904607140437152804769850648819190808214081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G010082P05AtanP4 : Rat := ((523597869153327507913833048798911173318240562982412204735691298870645804836176641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G010082P05AtanP5 : Rat := ((79204040666345517468194926799667032130412921773444573245044999082417227528788408565281934433755044801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G010082P05AtanP6 : Rat := ((11981103108804061616660176989725003102025476310888596696429934183988779535080321765407632536615829541411415238780726674561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G010082P05AtanH6_exact : hsum (-q11EdgeS004G010082P05AtanDown ^ 2) 6 0 = q11EdgeS004G010082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge8 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (-151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G010082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G010082P05AtanH5_exact : hsum (-q11EdgeS004G010082P05AtanDown ^ 2) 5 1 = q11EdgeS004G010082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge8 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (-151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-151268836892748781761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH6)) = q11EdgeS004G010082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P05AtanDown ^ 2) 5 0 q11EdgeS004G010082P05AtanH6 q11EdgeS004G010082P05AtanH5 q11EdgeS004G010082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a02de03aa1be3916 : q11EdgeS004G010082P05AtanH4 = N3.frac (13296822596228886182732087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanH4_exact : hsum (-q11EdgeS004G010082P05AtanDown ^ 2) 4 2 = q11EdgeS004G010082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge8 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (-151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P05AtanH4 = N3.frac (13296822596228886182732087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a02de03aa1be3916
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-151268836892748781761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-151268836892748781761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH5) = N3.frac (-151268836892748781761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-151268836892748781761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296822596228886182732087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH5)) = N3.frac (13296822596228886182732087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296822596228886182732087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296822596228886182732087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH5)) = q11EdgeS004G010082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P05AtanDown ^ 2) 4 1 q11EdgeS004G010082P05AtanH5 q11EdgeS004G010082P05AtanH4 q11EdgeS004G010082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_08bcae8ff929f2a9 : q11EdgeS004G010082P05AtanH3 = N3.frac (16074953592393320395081022394320352205312228477575) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanH3_exact : hsum (-q11EdgeS004G010082P05AtanDown ^ 2) 3 3 = q11EdgeS004G010082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge8 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (-151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P05AtanH3 = N3.frac (16074953592393320395081022394320352205312228477575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08bcae8ff929f2a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P05AtanH4 = N3.frac (13296822596228886182732087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a02de03aa1be3916
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-151268836892748781761 : Int) * (13296822596228886182732087 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-223488320944529308501537936965858700432785023 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH4) = N3.frac (-223488320944529308501537936965858700432785023) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-223488320944529308501537936965858700432785023 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074953592393320395081022394320352205312228477575 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH4)) = N3.frac (16074953592393320395081022394320352205312228477575) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074953592393320395081022394320352205312228477575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074953592393320395081022394320352205312228477575 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH4)) = q11EdgeS004G010082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P05AtanDown ^ 2) 3 2 q11EdgeS004G010082P05AtanH4 q11EdgeS004G010082P05AtanH3 q11EdgeS004G010082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af8ed952919b9d06 : q11EdgeS004G010082P05AtanH2 = N3.frac (136035065790270462121579843988593020165473122721346510954970221634744174877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanH2_exact : hsum (-q11EdgeS004G010082P05AtanDown ^ 2) 2 4 = q11EdgeS004G010082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge8 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (-151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P05AtanH2 = N3.frac (136035065790270462121579843988593020165473122721346510954970221634744174877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af8ed952919b9d06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P05AtanH3 = N3.frac (16074953592393320395081022394320352205312228477575) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08bcae8ff929f2a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-151268836892748781761 : Int) * (16074953592393320395081022394320352205312228477575 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2431639533026251266812713722341110648627467615229764078691172957509575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH3) = N3.frac (-2431639533026251266812713722341110648627467615229764078691172957509575) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2431639533026251266812713722341110648627467615229764078691172957509575 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136035065790270462121579843988593020165473122721346510954970221634744174877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH3)) = N3.frac (136035065790270462121579843988593020165473122721346510954970221634744174877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136035065790270462121579843988593020165473122721346510954970221634744174877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136035065790270462121579843988593020165473122721346510954970221634744174877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH3)) = q11EdgeS004G010082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P05AtanDown ^ 2) 2 3 q11EdgeS004G010082P05AtanH3 q11EdgeS004G010082P05AtanH2 q11EdgeS004G010082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9e5c9fb9e5ecf8c2 : q11EdgeS004G010082P05AtanH1 = N3.frac (822293275231014213405509292129476687228158247593521825201585548589856752601794988975227404794526569) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanH1_exact : hsum (-q11EdgeS004G010082P05AtanDown ^ 2) 1 5 = q11EdgeS004G010082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge8 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (-151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P05AtanH1 = N3.frac (822293275231014213405509292129476687228158247593521825201585548589856752601794988975227404794526569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e5c9fb9e5ecf8c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P05AtanH2 = N3.frac (136035065790270462121579843988593020165473122721346510954970221634744174877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af8ed952919b9d06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-151268836892748781761 : Int) * (136035065790270462121579843988593020165473122721346510954970221634744174877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-20577866178722772191354915266958964627664504596497076008490140565947274583874261204332892018397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH2) = N3.frac (-20577866178722772191354915266958964627664504596497076008490140565947274583874261204332892018397) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-20577866178722772191354915266958964627664504596497076008490140565947274583874261204332892018397 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822293275231014213405509292129476687228158247593521825201585548589856752601794988975227404794526569 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH2)) = N3.frac (822293275231014213405509292129476687228158247593521825201585548589856752601794988975227404794526569) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822293275231014213405509292129476687228158247593521825201585548589856752601794988975227404794526569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822293275231014213405509292129476687228158247593521825201585548589856752601794988975227404794526569 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH2)) = q11EdgeS004G010082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P05AtanDown ^ 2) 1 4 q11EdgeS004G010082P05AtanH2 q11EdgeS004G010082P05AtanH1 q11EdgeS004G010082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5f2749ff9f9b04b0 : q11EdgeS004G010082P05AtanH0 = N3.frac (994124740614350165527237528687336286951803231791738165722792625424598037890109849603473571837550372587922068246509285913757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanH0_exact : hsum (-q11EdgeS004G010082P05AtanDown ^ 2) 0 6 = q11EdgeS004G010082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge8 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (-151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G010082P05AtanH0 = N3.frac (994124740614350165527237528687336286951803231791738165722792625424598037890109849603473571837550372587922068246509285913757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5f2749ff9f9b04b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G010082P05AtanH1 = N3.frac (822293275231014213405509292129476687228158247593521825201585548589856752601794988975227404794526569) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e5c9fb9e5ecf8c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-151268836892748781761 : Int) * (822293275231014213405509292129476687228158247593521825201585548589856752601794988975227404794526569 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-41462449109641490291352533823284665133498447512886717011226843551296586374010328939889175302692514900652962998499036003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH1) = N3.frac (-41462449109641490291352533823284665133498447512886717011226843551296586374010328939889175302692514900652962998499036003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-41462449109641490291352533823284665133498447512886717011226843551296586374010328939889175302692514900652962998499036003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994124740614350165527237528687336286951803231791738165722792625424598037890109849603473571837550372587922068246509285913757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH1)) = N3.frac (994124740614350165527237528687336286951803231791738165722792625424598037890109849603473571837550372587922068246509285913757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994124740614350165527237528687336286951803231791738165722792625424598037890109849603473571837550372587922068246509285913757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994124740614350165527237528687336286951803231791738165722792625424598037890109849603473571837550372587922068246509285913757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G010082P05AtanDown ^ 2)) * q11EdgeS004G010082P05AtanH1)) = q11EdgeS004G010082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G010082P05AtanDown ^ 2) 0 5 q11EdgeS004G010082P05AtanH1 q11EdgeS004G010082P05AtanH0 q11EdgeS004G010082P05AtanH1_exact hBridge33
theorem q11EdgeS004G010082P05AtanP0_exact : (q11EdgeS004G010082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G010082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G010082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G010082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1a8f89de383524c8 : q11EdgeS004G010082P05AtanP1 = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanP1_exact : (q11EdgeS004G010082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G010082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G010082P05AtanP1 = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a8f89de383524c8
  have hBridge2 : q11EdgeS004G010082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge10 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (151268836892748781761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P05AtanP0 * (q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151268836892748781761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (151268836892748781761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P05AtanP0 * (q11EdgeS004G010082P05AtanDown ^ 2)) = q11EdgeS004G010082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05AtanDown ^ 2) 0 q11EdgeS004G010082P05AtanP0 q11EdgeS004G010082P05AtanP1 q11EdgeS004G010082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0943a37b02ab816 : q11EdgeS004G010082P05AtanP2 = N3.frac (22882261014885034911809387727749606261121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanP2_exact : (q11EdgeS004G010082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G010082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G010082P05AtanP2 = N3.frac (22882261014885034911809387727749606261121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0943a37b02ab816
  have hBridge2 : q11EdgeS004G010082P05AtanP1 = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a8f89de383524c8
  have hBridge3 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge10 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151268836892748781761 : Int) * (151268836892748781761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (22882261014885034911809387727749606261121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P05AtanP1 * (q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (22882261014885034911809387727749606261121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22882261014885034911809387727749606261121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (22882261014885034911809387727749606261121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P05AtanP1 * (q11EdgeS004G010082P05AtanDown ^ 2)) = q11EdgeS004G010082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05AtanDown ^ 2) 1 q11EdgeS004G010082P05AtanP1 q11EdgeS004G010082P05AtanP2 q11EdgeS004G010082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e43176529aaae4cc : q11EdgeS004G010082P05AtanP3 = N3.frac (3461373009197948549904607140437152804769850648819190808214081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanP3_exact : (q11EdgeS004G010082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G010082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G010082P05AtanP3 = N3.frac (3461373009197948549904607140437152804769850648819190808214081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e43176529aaae4cc
  have hBridge2 : q11EdgeS004G010082P05AtanP2 = N3.frac (22882261014885034911809387727749606261121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0943a37b02ab816
  have hBridge3 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge10 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22882261014885034911809387727749606261121 : Int) * (151268836892748781761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3461373009197948549904607140437152804769850648819190808214081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P05AtanP2 * (q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (3461373009197948549904607140437152804769850648819190808214081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3461373009197948549904607140437152804769850648819190808214081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3461373009197948549904607140437152804769850648819190808214081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P05AtanP2 * (q11EdgeS004G010082P05AtanDown ^ 2)) = q11EdgeS004G010082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05AtanDown ^ 2) 2 q11EdgeS004G010082P05AtanP2 q11EdgeS004G010082P05AtanP3 q11EdgeS004G010082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bcf17a5f263a0367 : q11EdgeS004G010082P05AtanP4 = N3.frac (523597869153327507913833048798911173318240562982412204735691298870645804836176641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanP4_exact : (q11EdgeS004G010082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G010082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G010082P05AtanP4 = N3.frac (523597869153327507913833048798911173318240562982412204735691298870645804836176641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcf17a5f263a0367
  have hBridge2 : q11EdgeS004G010082P05AtanP3 = N3.frac (3461373009197948549904607140437152804769850648819190808214081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e43176529aaae4cc
  have hBridge3 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge10 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3461373009197948549904607140437152804769850648819190808214081 : Int) * (151268836892748781761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (523597869153327507913833048798911173318240562982412204735691298870645804836176641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P05AtanP3 * (q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (523597869153327507913833048798911173318240562982412204735691298870645804836176641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (523597869153327507913833048798911173318240562982412204735691298870645804836176641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (523597869153327507913833048798911173318240562982412204735691298870645804836176641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P05AtanP3 * (q11EdgeS004G010082P05AtanDown ^ 2)) = q11EdgeS004G010082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05AtanDown ^ 2) 3 q11EdgeS004G010082P05AtanP3 q11EdgeS004G010082P05AtanP4 q11EdgeS004G010082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf56192ea6451aa6 : q11EdgeS004G010082P05AtanP5 = N3.frac (79204040666345517468194926799667032130412921773444573245044999082417227528788408565281934433755044801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanP5_exact : (q11EdgeS004G010082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G010082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G010082P05AtanP5 = N3.frac (79204040666345517468194926799667032130412921773444573245044999082417227528788408565281934433755044801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf56192ea6451aa6
  have hBridge2 : q11EdgeS004G010082P05AtanP4 = N3.frac (523597869153327507913833048798911173318240562982412204735691298870645804836176641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcf17a5f263a0367
  have hBridge3 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge10 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (523597869153327507913833048798911173318240562982412204735691298870645804836176641 : Int) * (151268836892748781761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (79204040666345517468194926799667032130412921773444573245044999082417227528788408565281934433755044801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P05AtanP4 * (q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (79204040666345517468194926799667032130412921773444573245044999082417227528788408565281934433755044801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79204040666345517468194926799667032130412921773444573245044999082417227528788408565281934433755044801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (79204040666345517468194926799667032130412921773444573245044999082417227528788408565281934433755044801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P05AtanP4 * (q11EdgeS004G010082P05AtanDown ^ 2)) = q11EdgeS004G010082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05AtanDown ^ 2) 4 q11EdgeS004G010082P05AtanP4 q11EdgeS004G010082P05AtanP5 q11EdgeS004G010082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d69eff551aa2e788 : q11EdgeS004G010082P05AtanP6 = N3.frac (11981103108804061616660176989725003102025476310888596696429934183988779535080321765407632536615829541411415238780726674561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanP6_exact : (q11EdgeS004G010082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G010082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G010082P05AtanP6 = N3.frac (11981103108804061616660176989725003102025476310888596696429934183988779535080321765407632536615829541411415238780726674561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d69eff551aa2e788
  have hBridge2 : q11EdgeS004G010082P05AtanP5 = N3.frac (79204040666345517468194926799667032130412921773444573245044999082417227528788408565281934433755044801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf56192ea6451aa6
  have hBridge3 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12299139681 : Int) * (12299139681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (151268836892748781761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G010082P05AtanDown ^ 2) = (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanDown) := pow_two q11EdgeS004G010082P05AtanDown
  have hBridge10 : (q11EdgeS004G010082P05AtanDown ^ 2) = N3.frac (151268836892748781761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79204040666345517468194926799667032130412921773444573245044999082417227528788408565281934433755044801 : Int) * (151268836892748781761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11981103108804061616660176989725003102025476310888596696429934183988779535080321765407632536615829541411415238780726674561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G010082P05AtanP5 * (q11EdgeS004G010082P05AtanDown ^ 2)) = N3.frac (11981103108804061616660176989725003102025476310888596696429934183988779535080321765407632536615829541411415238780726674561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11981103108804061616660176989725003102025476310888596696429934183988779535080321765407632536615829541411415238780726674561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11981103108804061616660176989725003102025476310888596696429934183988779535080321765407632536615829541411415238780726674561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G010082P05AtanP5 * (q11EdgeS004G010082P05AtanDown ^ 2)) = q11EdgeS004G010082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G010082P05AtanDown ^ 2) 5 q11EdgeS004G010082P05AtanP5 q11EdgeS004G010082P05AtanP6 q11EdgeS004G010082P05AtanP5_exact hBridge19
def q11EdgeS004G010082P05AtanSeries : QI := ⟨((192158067022889185768043342306789532203592856542330890886393928521467282106655234806986147558023268811167795558148429373640468983585539652569570827832760926111 : Rat) / (5005 * 2 ^ 520)), ((192158067038513537262374996889945140424968560146931624834066605208130282184662859949303284543085394630680622197002946109897724570158087206061044549234376638561 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G010082P05AtanShifted : QI := ⟨((777934335523709108046810831277504976653679338917683023168125330378437804001993814469980758597256877100631646199773087125274651360645870294924863046445034049759391794165962607 : Rat) / (477313995361328125 * 2 ^ 520)), ((155586867105039832464302786882477627621254016403270451688562227302442161742343214606584060632138958582242371036440705353065640790123668085182966297803161370300216800792545309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G010082P05AtanPositive : QI := ⟨((359110310194082321535096515958975671421622268350772360708944046623615997239539044340273849316747427006350447319067141189383897331203711812752673079499392943999448082144032739 : Rat) / (95462799072265625 * 2 ^ 520)), ((1795551550971901661958377342926021613590410092068842105697828185972075760543099416912969365972677748915927828983811720740243133173020248272453900024573815717854887260809341073 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G010082P05AtanValue : QI := ⟨((602512131077 : Rat) / 549755813888), ((301256065539 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_982798ad23125a1b : q11EdgeS004G010082P05AtanSeries.lo = N3.frac (192158067022889185768043342306789532203592856542330890886393928521467282106655234806986147558023268811167795558148429373640468983585539652569570827832760926111) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcf04d0d2cfa2904 : q11EdgeS004G010082P05AtanSeries.hi = N3.frac (192158067038513537262374996889945140424968560146931624834066605208130282184662859949303284543085394630680622197002946109897724570158087206061044549234376638561) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanSeries_exact : atser q11EdgeS004G010082P05AtanRatio = q11EdgeS004G010082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G010082P05AtanRatio q11EdgeS004G010082P05AtanDown q11EdgeS004G010082P05AtanUp q11EdgeS004G010082P05AtanH0 q11EdgeS004G010082P05AtanP6 q11EdgeS004G010082P05AtanSeries
    q11EdgeS004G010082P05AtanDown_exact q11EdgeS004G010082P05AtanUp_exact q11EdgeS004G010082P05AtanH0_exact q11EdgeS004G010082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P05AtanDown = N3.frac (12299139681) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G010082P05AtanUp = N3.frac (6149569841) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G010082P05AtanH0 = N3.frac (994124740614350165527237528687336286951803231791738165722792625424598037890109849603473571837550372587922068246509285913757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5f2749ff9f9b04b0
  have hBridge7 : q11EdgeS004G010082P05AtanP6 = N3.frac (11981103108804061616660176989725003102025476310888596696429934183988779535080321765407632536615829541411415238780726674561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d69eff551aa2e788
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12299139681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12299139681 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G010082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (12299139681 : Int) * (994124740614350165527237528687336286951803231791738165722792625424598037890109849603473571837550372587922068246509285913757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (12226879045153786438864965375390793569040125662633807602003352825493843201288991568707023922822019873332446970906232448116863062491517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanH0) = N3.frac (12226879045153786438864965375390793569040125662633807602003352825493843201288991568707023922822019873332446970906232448116863062491517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12299139681 : Int) * (11981103108804061616660176989725003102025476310888596696429934183988779535080321765407632536615829541411415238780726674561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (147357260667644494683434193506809914929969627168175431999466914558514753238667116947172986471358434565505169909656125501108368355041 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanP6) = N3.frac (147357260667644494683434193506809914929969627168175431999466914558514753238667116947172986471358434565505169909656125501108368355041) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (147357260667644494683434193506809914929969627168175431999466914558514753238667116947172986471358434565505169909656125501108368355041 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (147357260667644494683434193506809914929969627168175431999466914558514753238667116947172986471358434565505169909656125501108368355041 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanP6) / (13 : Rat)) = N3.frac (147357260667644494683434193506809914929969627168175431999466914558514753238667116947172986471358434565505169909656125501108368355041) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((12226879045153786438864965375390793569040125662633807602003352825493843201288991568707023922822019873332446970906232448116863062491517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (147357260667644494683434193506809914929969627168175431999466914558514753238667116947172986471358434565505169909656125501108368355041 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (192158067022889185768043342306789532203592856542330890886393928521467282106655234806986147558023268811167795558148429373640468983585539652569570827832760926111 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanH0) - ((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanP6) / (13 : Rat))) = N3.frac (192158067022889185768043342306789532203592856542330890886393928521467282106655234806986147558023268811167795558148429373640468983585539652569570827832760926111) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((12226879045153786438864965375390793569040125662633807602003352825493843201288991568707023922822019873332446970906232448116863062491517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (147357260667644494683434193506809914929969627168175431999466914558514753238667116947172986471358434565505169909656125501108368355041 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (192158067022889185768043455771880246289853762786659891130028424598080201601737874396510357614383262584847844881348012319635084422566370087786206681276394307681 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanH0) + ((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanP6) / (13 : Rat))) = N3.frac (192158067022889185768043455771880246289853762786659891130028424598080201601737874396510357614383262584847844881348012319635084422566370087786206681276394307681) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6149569841 : Int) * 1099511627776 - (12299139681 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G010082P05AtanUp - q11EdgeS004G010082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((192158067022889185768043455771880246289853762786659891130028424598080201601737874396510357614383262584847844881348012319635084422566370087786206681276394307681 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (192158067038513537262374996889945140424968560146931624834066605208130282184662859949303284543085394630680622197002946109897724570158087206061044549234376638561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanH0) + ((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P05AtanUp - q11EdgeS004G010082P05AtanDown)) = N3.frac (192158067038513537262374996889945140424968560146931624834066605208130282184662859949303284543085394630680622197002946109897724570158087206061044549234376638561) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G010082P05AtanSeries.lo = N3.frac (192158067022889185768043342306789532203592856542330890886393928521467282106655234806986147558023268811167795558148429373640468983585539652569570827832760926111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_982798ad23125a1b
  have hBridge52 : q11EdgeS004G010082P05AtanSeries.hi = N3.frac (192158067038513537262374996889945140424968560146931624834066605208130282184662859949303284543085394630680622197002946109897724570158087206061044549234376638561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcf04d0d2cfa2904
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (192158067022889185768043342306789532203592856542330890886393928521467282106655234806986147558023268811167795558148429373640468983585539652569570827832760926111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (192158067022889185768043342306789532203592856542330890886393928521467282106655234806986147558023268811167795558148429373640468983585539652569570827832760926111 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanH0) - ((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanP6) / (13 : Rat))) = q11EdgeS004G010082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (192158067038513537262374996889945140424968560146931624834066605208130282184662859949303284543085394630680622197002946109897724570158087206061044549234376638561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (192158067038513537262374996889945140424968560146931624834066605208130282184662859949303284543085394630680622197002946109897724570158087206061044549234376638561 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanH0) + ((q11EdgeS004G010082P05AtanDown * q11EdgeS004G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G010082P05AtanUp - q11EdgeS004G010082P05AtanDown)) = q11EdgeS004G010082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_40316ac1b81d165c : q11EdgeS004G010082P05AtanShifted.lo = N3.frac (777934335523709108046810831277504976653679338917683023168125330378437804001993814469980758597256877100631646199773087125274651360645870294924863046445034049759391794165962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc33561f175cdeaf : q11EdgeS004G010082P05AtanShifted.hi = N3.frac (155586867105039832464302786882477627621254016403270451688562227302442161742343214606584060632138958582242371036440705353065640790123668085182966297803161370300216800792545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanShifted_exact : atanS q11EdgeS004G010082P05AtanReduced = q11EdgeS004G010082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G010082P05AtanReduced q11EdgeS004G010082P05AtanRatio q11EdgeS004G010082P05AtanIndex q11EdgeS004G010082P05AtanSeries q11EdgeS004G010082P05AtanShifted
    q11EdgeS004G010082P05AtanIndex_exact q11EdgeS004G010082P05AtanRatio_exact q11EdgeS004G010082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G010082P05AtanSeries.lo = N3.frac (192158067022889185768043342306789532203592856542330890886393928521467282106655234806986147558023268811167795558148429373640468983585539652569570827832760926111) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_982798ad23125a1b
  have hBridge9 : q11EdgeS004G010082P05AtanSeries.hi = N3.frac (192158067038513537262374996889945140424968560146931624834066605208130282184662859949303284543085394630680622197002946109897724570158087206061044549234376638561) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcf04d0d2cfa2904
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (192158067022889185768043342306789532203592856542330890886393928521467282106655234806986147558023268811167795558148429373640468983585539652569570827832760926111 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (777934335523709108046810831277504976653679338917683023168125330378437804001993814469980758597256877100631646199773087125274651360645870294924863046445034049759391794165962607 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G010082P05AtanSeries.lo) = N3.frac (777934335523709108046810831277504976653679338917683023168125330378437804001993814469980758597256877100631646199773087125274651360645870294924863046445034049759391794165962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (192158067038513537262374996889945140424968560146931624834066605208130282184662859949303284543085394630680622197002946109897724570158087206061044549234376638561 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (155586867105039832464302786882477627621254016403270451688562227302442161742343214606584060632138958582242371036440705353065640790123668085182966297803161370300216800792545309 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G010082P05AtanSeries.hi) = N3.frac (155586867105039832464302786882477627621254016403270451688562227302442161742343214606584060632138958582242371036440705353065640790123668085182966297803161370300216800792545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G010082P05AtanShifted.lo = N3.frac (777934335523709108046810831277504976653679338917683023168125330378437804001993814469980758597256877100631646199773087125274651360645870294924863046445034049759391794165962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40316ac1b81d165c
  have hBridge21 : q11EdgeS004G010082P05AtanShifted.hi = N3.frac (155586867105039832464302786882477627621254016403270451688562227302442161742343214606584060632138958582242371036440705353065640790123668085182966297803161370300216800792545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc33561f175cdeaf
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (777934335523709108046810831277504976653679338917683023168125330378437804001993814469980758597256877100631646199773087125274651360645870294924863046445034049759391794165962607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (777934335523709108046810831277504976653679338917683023168125330378437804001993814469980758597256877100631646199773087125274651360645870294924863046445034049759391794165962607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G010082P05AtanSeries.lo) = q11EdgeS004G010082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (155586867105039832464302786882477627621254016403270451688562227302442161742343214606584060632138958582242371036440705353065640790123668085182966297803161370300216800792545309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (155586867105039832464302786882477627621254016403270451688562227302442161742343214606584060632138958582242371036440705353065640790123668085182966297803161370300216800792545309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G010082P05AtanSeries.hi) = q11EdgeS004G010082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G010082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e67ab718130c22e2 : q11EdgeS004G010082P05AtanPositive.lo = N3.frac (359110310194082321535096515958975671421622268350772360708944046623615997239539044340273849316747427006350447319067141189383897331203711812752673079499392943999448082144032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb0437a8b3c04309 : q11EdgeS004G010082P05AtanPositive.hi = N3.frac (1795551550971901661958377342926021613590410092068842105697828185972075760543099416912969365972677748915927828983811720740243133173020248272453900024573815717854887260809341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G010082P05AtanPositive_exact : atanP q11EdgeS004G010082P05AtanMagnitude = q11EdgeS004G010082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G010082P05AtanMagnitude q11EdgeS004G010082P05AtanReduced q11EdgeS004G010082P05AtanShifted q11EdgeS004G010082P05AtanPositive
    q11EdgeS004G010082P05AtanReduced_exact q11EdgeS004G010082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P05AtanMagnitude = N3.frac (55714957092159000677) (28640894746875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28640894746875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28640894746874999999 rfl
  have hInt7 : (1 : Int) * 28640894746875000000 < (55714957092159000677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27074062345284000676 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G010082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G010082P05AtanShifted.lo = N3.frac (777934335523709108046810831277504976653679338917683023168125330378437804001993814469980758597256877100631646199773087125274651360645870294924863046445034049759391794165962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40316ac1b81d165c
  have hBridge24 : q11EdgeS004G010082P05AtanShifted.hi = N3.frac (155586867105039832464302786882477627621254016403270451688562227302442161742343214606584060632138958582242371036440705353065640790123668085182966297803161370300216800792545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc33561f175cdeaf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (155586867105039832464302786882477627621254016403270451688562227302442161742343214606584060632138958582242371036440705353065640790123668085182966297803161370300216800792545309 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (359110310194082321535096515958975671421622268350772360708944046623615997239539044340273849316747427006350447319067141189383897331203711812752673079499392943999448082144032739 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P05AtanShifted.hi) = N3.frac (359110310194082321535096515958975671421622268350772360708944046623615997239539044340273849316747427006350447319067141189383897331203711812752673079499392943999448082144032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (777934335523709108046810831277504976653679338917683023168125330378437804001993814469980758597256877100631646199773087125274651360645870294924863046445034049759391794165962607 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1795551550971901661958377342926021613590410092068842105697828185972075760543099416912969365972677748915927828983811720740243133173020248272453900024573815717854887260809341073 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P05AtanShifted.lo) = N3.frac (1795551550971901661958377342926021613590410092068842105697828185972075760543099416912969365972677748915927828983811720740243133173020248272453900024573815717854887260809341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G010082P05AtanPositive.lo = N3.frac (359110310194082321535096515958975671421622268350772360708944046623615997239539044340273849316747427006350447319067141189383897331203711812752673079499392943999448082144032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e67ab718130c22e2
  have hBridge46 : q11EdgeS004G010082P05AtanPositive.hi = N3.frac (1795551550971901661958377342926021613590410092068842105697828185972075760543099416912969365972677748915927828983811720740243133173020248272453900024573815717854887260809341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb0437a8b3c04309
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (359110310194082321535096515958975671421622268350772360708944046623615997239539044340273849316747427006350447319067141189383897331203711812752673079499392943999448082144032739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (359110310194082321535096515958975671421622268350772360708944046623615997239539044340273849316747427006350447319067141189383897331203711812752673079499392943999448082144032739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G010082P05AtanShifted.hi) = q11EdgeS004G010082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1795551550971901661958377342926021613590410092068842105697828185972075760543099416912969365972677748915927828983811720740243133173020248272453900024573815717854887260809341073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1795551550971901661958377342926021613590410092068842105697828185972075760543099416912969365972677748915927828983811720740243133173020248272453900024573815717854887260809341073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G010082P05AtanShifted.lo) = q11EdgeS004G010082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G010082P05AtanValue_exact : atanI q11EdgeS004G010082P05AtanArgument = q11EdgeS004G010082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G010082P05AtanArgument q11EdgeS004G010082P05AtanMagnitude q11EdgeS004G010082P05AtanPositive q11EdgeS004G010082P05AtanValue
    q11EdgeS004G010082P05AtanMagnitude_exact q11EdgeS004G010082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P05AtanArgument = N3.frac (55714957092159000677) (28640894746875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28640894746875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28640894746874999999 rfl
  have hInt7 : (0 : Int) * 28640894746875000000 ≤ (55714957092159000677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55714957092159000677 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G010082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G010082P05AtanPositive.lo = N3.frac (359110310194082321535096515958975671421622268350772360708944046623615997239539044340273849316747427006350447319067141189383897331203711812752673079499392943999448082144032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e67ab718130c22e2
  have hBridge10 : q11EdgeS004G010082P05AtanPositive.hi = N3.frac (1795551550971901661958377342926021613590410092068842105697828185972075760543099416912969365972677748915927828983811720740243133173020248272453900024573815717854887260809341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb0437a8b3c04309
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1205024262154 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (359110310194082321535096515958975671421622268350772360708944046623615997239539044340273849316747427006350447319067141189383897331203711812752673079499392943999448082144032739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249363327686425139281668565762609266200243240003650038117233468363255299661376943430125606978107233186806198776499187895459164578669331107632817464163982043786796942925758464 rfl
  have hInt13 : (359110310194082321535096515958975671421622268350772360708944046623615997239539044340273849316747427006350447319067141189383897331203711812752673079499392943999448082144032739 : Int) * 1099511627776 < ((1205024262154 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78303072163978661906651722889833408936642628805260747310043997583167693358730979513689729263715772943997558304669575212563482801573796737005368147532555556213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G010082P05AtanPositive.lo) = N3.frac (1205024262154) 1099511627776 := root129_rdn_cert (1205024262154 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1205024262156 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1795551550971901661958377342926021613590410092068842105697828185972075760543099416912969365972677748915927828983811720740243133173020248272453900024573815717854887260809341073 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1246816649240328094096013880248595644471371593713739083397738728425109074972057129361584177668032650142350977817390923037742746781114109575934724565008399089444454360204443647 rfl
  have hInt17 : (1795551550971901661958377342926021613590410092068842105697828185972075760543099416912969365972677748915927828983811720740243133173020248272453900024573815717854887260809341073 : Int) * 1099511627776 ≤ (1205024262156 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 391515350011690911845587563013617731213057750330814843738648601307005890128482485357492503541082380511667807588452892502370490120101529647256203493474288910555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G010082P05AtanPositive.hi) = N3.frac (1205024262156) 1099511627776 := root129_rup_cert (1205024262156 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G010082P05AtanValue.lo = N3.frac (602512131077) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G010082P05AtanValue.hi = N3.frac (301256065539) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1205024262154 : Int) * 549755813888 = (602512131077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G010082P05AtanPositive.lo) = q11EdgeS004G010082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1205024262156 : Int) * 274877906944 = (301256065539 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G010082P05AtanPositive.hi) = q11EdgeS004G010082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G010082P05 : EV := ⟨⟨((-11000982741 : Rat) / 137438953472), ((-22001965481 : Rat) / 274877906944)⟩, ⟨((412026530951 : Rat) / 1099511627776), ((51503316369 : Rat) / 137438953472)⟩, ⟨((602512131077 : Rat) / 549755813888), ((301256065539 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G010082P05AtU_exact : edge q11EdgeS004G010082P05U q11EdgeS004G010082Y = q11EdgeS004G010082P05 := by
  refine q11Edge082_exact q11EdgeS004G010082P05U q11EdgeS004G010082Y q11EdgeS004G010082P05LogArgument q11EdgeS004G010082P05AtanArgument q11EdgeS004G010082P05LogValue q11EdgeS004G010082P05AtanValue q11EdgeS004G010082P05
    q11EdgeS004G010082P05LogArgument_exact q11EdgeS004G010082P05AtanArgument_exact q11EdgeS004G010082P05LogValue_exact q11EdgeS004G010082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G010082P05U = N3.frac (55714957092159000677) (43066943433321302500) := rfl
  have hBridge5 : q11EdgeS004G010082Y = N3.frac (11456357898750000) (17226777373328521) := rfl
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
  have hInt17 : 0 < (43066943433321302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43066943433321302499 rfl
  have hInt18 : (0 : Int) * 43066943433321302500 ≤ (55714957092159000677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55714957092159000677 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G010082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17226777373328521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17226777373328520 rfl
  have hInt22 : (0 : Int) * 17226777373328521 ≤ (11456357898750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11456357898750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G010082P05LogValue.lo = N3.frac (412026530951) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G010082P05LogValue.hi = N3.frac (51503316369) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (412026530951 : Int) * (1099511627776 : Int) = (412026530951 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.lo) = N3.frac (412026530951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (51503316369 : Int) * (137438953472 : Int) = (51503316369 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.hi) = N3.frac (51503316369) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G010082P05AtanValue.lo = N3.frac (602512131077) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G010082P05AtanValue.hi = N3.frac (301256065539) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((412026530951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-687485096825 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.lo) - (1 : Rat)) = N3.frac (-687485096825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1894104203108320777191659929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55714957092159000677 : Int) * (-687485096825 : Int) * (1894104203108320777191659929600 : Int) = (-1532128106844146041148903422021 : Int) * 43066943433321302500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1532128106844146041148903422021) (1894104203108320777191659929600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11456357898750000 : Int) * (602512131077 : Int) * (591907563471350242872393728 : Int) = (431412163247292768403359375 : Int) * 17226777373328521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G010082Y * q11EdgeS004G010082P05AtanValue.lo) = N3.frac (431412163247292768403359375) (591907563471350242872393728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1894104203108320777191659929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (591907563471350242872393728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1894104203108320777191659929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1532128106844146041148903422021 : Int) * 591907563471350242872393728 + (431412163247292768403359375 : Int) * 1894104203108320777191659929600) * (1894104203108320777191659929600 : Int) = (-151609184452809182258153422021 : Int) * 1894104203108320777191659929600 * 591907563471350242872393728 := rfl
  have hBridge57 : ((q11EdgeS004G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P05AtanValue.lo)) = N3.frac (-151609184452809182258153422021) (1894104203108320777191659929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((51503316369 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-85935637103 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.hi) - (1 : Rat)) = N3.frac (-85935637103) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (43066943433321302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5919075634713502428723937280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (55714957092159000677 : Int) * (-85935637103 : Int) * (5919075634713502428723937280000 : Int) = (-4787900333880992008953803318731 : Int) * 43066943433321302500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4787900333880992008953803318731) (5919075634713502428723937280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17226777373328521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (295953781735675121436196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11456357898750000 : Int) * (301256065539 : Int) * (295953781735675121436196864 : Int) = (215706081624004395386015625 : Int) * 17226777373328521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G010082Y * q11EdgeS004G010082P05AtanValue.hi) = N3.frac (215706081624004395386015625) (295953781735675121436196864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5919075634713502428723937280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (295953781735675121436196864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5919075634713502428723937280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4787900333880992008953803318731 : Int) * 295953781735675121436196864 + (215706081624004395386015625 : Int) * 5919075634713502428723937280000) * (5919075634713502428723937280000 : Int) = (-473778701400904101233490818731 : Int) * 5919075634713502428723937280000 * 295953781735675121436196864 := rfl
  have hBridge77 : ((q11EdgeS004G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P05AtanValue.hi)) = N3.frac (-473778701400904101233490818731) (5919075634713502428723937280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1894104203108320777191659929600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-88007861928 : Int) * 1894104203108320777191659929600 ≤ (-151609184452809182258153422021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 901507546435530183112606613504 rfl
  have hInt80 : (-151609184452809182258153422021 : Int) * 1099511627776 < ((-88007861928 : Int)+1) * 1894104203108320777191659929600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 992596656672790594079053316095 rfl
  have hBridge81 : (rdn ((q11EdgeS004G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P05AtanValue.lo))) = N3.frac (-88007861928) 1099511627776 := root129_rdn_cert (-88007861928 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5919075634713502428723937280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-88007861924 : Int)-1) * 5919075634713502428723937280000 < (-473778701400904101233490818731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590138774978646530927303327743 rfl
  have hInt84 : (-473778701400904101233490818731 : Int) * 1099511627776 ≤ (-88007861924 : Int) * 5919075634713502428723937280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5328936859734855897796633952256 rfl
  have hBridge85 : (rup ((q11EdgeS004G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P05AtanValue.hi))) = N3.frac (-88007861924) 1099511627776 := root129_rup_cert (-88007861924 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G010082P05.g.lo = N3.frac (-11000982741) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-88007861928 : Int) * 137438953472 = (-11000982741 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P05AtanValue.lo))) = q11EdgeS004G010082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G010082P05.g.hi = N3.frac (-22001965481) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-88007861924 : Int) * 274877906944 = (-22001965481 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G010082Y * q11EdgeS004G010082P05AtanValue.hi))) = q11EdgeS004G010082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G010082P05.l.lo = N3.frac (412026530951) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (412026530951 : Int) * 1099511627776 = (412026530951 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.lo) = q11EdgeS004G010082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G010082P05.l.hi = N3.frac (51503316369) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (51503316369 : Int) * 137438953472 = (51503316369 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G010082P05LogValue.hi) = q11EdgeS004G010082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G010082P05.a.lo = N3.frac (602512131077) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (602512131077 : Int) * 549755813888 = (602512131077 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G010082P05AtanValue.lo = q11EdgeS004G010082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G010082P05.a.hi = N3.frac (301256065539) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (301256065539 : Int) * 274877906944 = (301256065539 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G010082P05AtanValue.hi = q11EdgeS004G010082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G010082P05_exact : edge (q11EdgeS004G010082X - pinnedEdge 5) q11EdgeS004G010082Y = q11EdgeS004G010082P05 := by
  rw [q11EdgeS004G010082P05U_exact]
  exact q11EdgeS004G010082P05AtU_exact

end Li2Lean.P0.Q11Data
end
