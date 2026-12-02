/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G013.Coordinates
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
def q11EdgeS002G013082P05U : Rat := ((59613649613011347037 : Rat) / 39264082995502002500)
def q11EdgeS002G013082P05LogArgument : Rat := ((3595081024351327430651368247117248679369 : Rat) / 1541668213477669505672646981510006250000)
def q11EdgeS002G013082P05AtanArgument : Rat := ((59613649613011347037 : Rat) / 6426025534375000000)
theorem q11EdgeS002G013082P05U_exact : q11EdgeS002G013082X - pinnedEdge 5 = q11EdgeS002G013082P05U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 32 - (28 : Int) * 78528165991004005000) * (39264082995502002500 : Int) = (59613649613011347037 : Int) * 78528165991004005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G013082X - pinnedEdge 5) = N3.frac (59613649613011347037) (39264082995502002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082P05U = N3.frac (59613649613011347037) (39264082995502002500) := rfl
  have hInt9 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59613649613011347037 : Int) * 39264082995502002500 = (59613649613011347037 : Int) * 39264082995502002500 := rfl
  have hBridge12 : (q11EdgeS002G013082X - pinnedEdge 5) = q11EdgeS002G013082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082P05LogArgument_exact : q11EdgeS002G013082P05U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082P05LogArgument := by
  have hBridge1 : q11EdgeS002G013082P05U = N3.frac (59613649613011347037) (39264082995502002500) := rfl
  have hInt2 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59613649613011347037 : Int) * (59613649613011347037 : Int) * (1541668213477669505672646981510006250000 : Int) = (3553787220182887926344727622117248679369 : Int) * 39264082995502002500 * 39264082995502002500 := rfl
  have hBridge6 : (q11EdgeS002G013082P05U * q11EdgeS002G013082P05U) = N3.frac (3553787220182887926344727622117248679369) (1541668213477669505672646981510006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05U ^ 2) = (q11EdgeS002G013082P05U * q11EdgeS002G013082P05U) := pow_two q11EdgeS002G013082P05U
  have hBridge8 : (q11EdgeS002G013082P05U ^ 2) = N3.frac (3553787220182887926344727622117248679369) (1541668213477669505672646981510006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt10 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2570410213750000 : Int) * (2570410213750000 : Int) * (246666914156427120907623517041601 : Int) = (6607008666950320689062500000000 : Int) * 15705633198200801 * 15705633198200801 := rfl
  have hBridge14 : (q11EdgeS002G013082Y * q11EdgeS002G013082Y) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G013082Y ^ 2) = (q11EdgeS002G013082Y * q11EdgeS002G013082Y) := pow_two q11EdgeS002G013082Y
  have hBridge16 : (q11EdgeS002G013082Y ^ 2) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := hBridge15.trans hBridge14
  have hInt17 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3553787220182887926344727622117248679369 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 1541668213477669505672646981510006250000) * (1541668213477669505672646981510006250000 : Int) = (3595081024351327430651368247117248679369 : Int) * 1541668213477669505672646981510006250000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082P05U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (3595081024351327430651368247117248679369) (1541668213477669505672646981510006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082P05LogArgument = N3.frac (3595081024351327430651368247117248679369) (1541668213477669505672646981510006250000) := rfl
  have hInt23 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3595081024351327430651368247117248679369 : Int) * 1541668213477669505672646981510006250000 = (3595081024351327430651368247117248679369 : Int) * 1541668213477669505672646981510006250000 := rfl
  have hBridge26 : ((q11EdgeS002G013082P05U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082P05AtanArgument_exact : q11EdgeS002G013082P05U / q11EdgeS002G013082Y = q11EdgeS002G013082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G013082P05U = N3.frac (59613649613011347037) (39264082995502002500) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59613649613011347037 : Int) * 15705633198200801 * (6426025534375000000 : Int) = (59613649613011347037 : Int) * 39264082995502002500 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082P05U / q11EdgeS002G013082Y) = N3.frac (59613649613011347037) (6426025534375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082P05AtanArgument = N3.frac (59613649613011347037) (6426025534375000000) := rfl
  have hInt10 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59613649613011347037 : Int) * 6426025534375000000 = (59613649613011347037 : Int) * 6426025534375000000 := rfl
  have hBridge13 : (q11EdgeS002G013082P05U / q11EdgeS002G013082Y) = q11EdgeS002G013082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082P05LogK : Int := 1
def q11EdgeS002G013082P05LogDown : Rat := ((160249841475 : Rat) / 137438953472)
def q11EdgeS002G013082P05LogUp : Rat := ((1281998731801 : Rat) / 1099511627776)
def q11EdgeS002G013082P05LogY : Rat := ((22810888003 : Rat) / 297688794947)
theorem q11EdgeS002G013082P05LogK_exact : logRed q11EdgeS002G013082P05LogArgument = q11EdgeS002G013082P05LogK := by
  have hBridge1 : q11EdgeS002G013082P05LogArgument = N3.frac (3595081024351327430651368247117248679369) (1541668213477669505672646981510006250000) := rfl
  have hInt2 : (1541668213477669505672646981510006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (704443345124208800384369289680187460729 : Int) * 3595081024351327430651368247117248679369 + (-1642721099550839916148103431714599639808 : Int) * 1541668213477669505672646981510006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082P05LogArgument.num = (3595081024351327430651368247117248679369 : Int) ∧ q11EdgeS002G013082P05LogArgument.den = (1541668213477669505672646981510006250000 : Nat) := N3.canonical hInt2 (704443345124208800384369289680187460729) (-1642721099550839916148103431714599639808) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3595081024351327430651368247117248679369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3595081024351327430651368247117248679369 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3595081024351327430651368247117248679369 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1541668213477669505672646981510006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1541668213477669505672646981510006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1541668213477669505672646981510006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3083336426955339011345293963020012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3595081024351327430651368247117248679369 : Int) * 1 * (3083336426955339011345293963020012500000 : Int) = (3595081024351327430651368247117248679369 : Int) * 1541668213477669505672646981510006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082P05LogArgument / pow2z (1 : Int)) = N3.frac (3595081024351327430651368247117248679369) (3083336426955339011345293963020012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3083336426955339011345293963020012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3083336426955339011345293963020012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3595081024351327430651368247117248679369 : Int) * 3 ≤ (4 : Int) * 3083336426955339011345293963020012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1548102634767373753427071110728303961893 rfl
  have hBridge42 : (q11EdgeS002G013082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3083336426955339011345293963020012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3083336426955339011345293963020012499999 rfl
  have hInt45 : (2 : Int) * 3083336426955339011345293963020012500000 ≤ (3595081024351327430651368247117248679369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4618570219143304269263516815311721038107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G013082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G013082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3595081024351327430651368247117248679369 : Int) - (Nat.log2 1541668213477669505672646981510006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G013082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G013082P05LogDown_exact : rdn (q11EdgeS002G013082P05LogArgument / pow2z q11EdgeS002G013082P05LogK) = q11EdgeS002G013082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P05LogArgument = N3.frac (3595081024351327430651368247117248679369) (1541668213477669505672646981510006250000) := rfl
  have hInt10 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3083336426955339011345293963020012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3595081024351327430651368247117248679369 : Int) * 1 * (3083336426955339011345293963020012500000 : Int) = (3595081024351327430651368247117248679369 : Int) * 1541668213477669505672646981510006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P05LogArgument / pow2z q11EdgeS002G013082P05LogK) = N3.frac (3595081024351327430651368247117248679369) (3083336426955339011345293963020012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3083336426955339011345293963020012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1281998731800 : Int) * 3083336426955339011345293963020012500000 ≤ (3595081024351327430651368247117248679369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1649569998112984859633791959447998553344 rfl
  have hInt18 : (3595081024351327430651368247117248679369 : Int) * 1099511627776 < ((1281998731800 : Int)+1) * 3083336426955339011345293963020012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1433766428842354151711502003572013946655 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082P05LogArgument / pow2z q11EdgeS002G013082P05LogK)) = N3.frac (1281998731800) 1099511627776 := root129_rdn_cert (1281998731800 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P05LogDown = N3.frac (160249841475) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281998731800 : Int) * 137438953472 = (160249841475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082P05LogArgument / pow2z q11EdgeS002G013082P05LogK)) = q11EdgeS002G013082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P05LogUp_exact : rup (q11EdgeS002G013082P05LogArgument / pow2z q11EdgeS002G013082P05LogK) = q11EdgeS002G013082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G013082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P05LogArgument = N3.frac (3595081024351327430651368247117248679369) (1541668213477669505672646981510006250000) := rfl
  have hInt10 : (1541668213477669505672646981510006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3083336426955339011345293963020012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3595081024351327430651368247117248679369 : Int) * 1 * (3083336426955339011345293963020012500000 : Int) = (3595081024351327430651368247117248679369 : Int) * 1541668213477669505672646981510006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P05LogArgument / pow2z q11EdgeS002G013082P05LogK) = N3.frac (3595081024351327430651368247117248679369) (3083336426955339011345293963020012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3083336426955339011345293963020012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1281998731801 : Int)-1) * 3083336426955339011345293963020012500000 < (3595081024351327430651368247117248679369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1649569998112984859633791959447998553343 rfl
  have hInt18 : (3595081024351327430651368247117248679369 : Int) * 1099511627776 ≤ (1281998731801 : Int) * 3083336426955339011345293963020012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1433766428842354151711502003572013946656 rfl
  have hBridge19 : (rup (q11EdgeS002G013082P05LogArgument / pow2z q11EdgeS002G013082P05LogK)) = N3.frac (1281998731801) 1099511627776 := root129_rup_cert (1281998731801 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P05LogUp = N3.frac (1281998731801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281998731801 : Int) * 1099511627776 = (1281998731801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082P05LogArgument / pow2z q11EdgeS002G013082P05LogK)) = q11EdgeS002G013082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P05LogY_exact : logCoordinate q11EdgeS002G013082P05LogDown = q11EdgeS002G013082P05LogY := by
  have hBridge1 : q11EdgeS002G013082P05LogDown = N3.frac (160249841475) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((160249841475 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (22810888003 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082P05LogDown - (1 : Rat)) = N3.frac (22810888003) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((160249841475 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (297688794947 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082P05LogDown + (1 : Rat)) = N3.frac (297688794947) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22810888003 : Int) * 137438953472 * (297688794947 : Int) = (22810888003 : Int) * 137438953472 * (297688794947 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082P05LogDown - (1 : Rat)) / (q11EdgeS002G013082P05LogDown + (1 : Rat))) = N3.frac (22810888003) (297688794947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082P05LogDown = ((q11EdgeS002G013082P05LogDown - (1 : Rat)) / (q11EdgeS002G013082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082P05LogDown = N3.frac (22810888003) (297688794947) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt23 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22810888003 : Int) * 297688794947 = (22810888003 : Int) * 297688794947 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082P05LogDown = q11EdgeS002G013082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082P05LogH0 : Rat := ((18974934999325576626241262749820938908364276847149588740384165697240396525657464060234087763714469271068451093917078092 : Rat) / 18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785)
def q11EdgeS002G013082P05LogH1 : Rat := ((71485117592400687011736006205907015594918320019217232702558428060817458003678055244251953929923 : Rat) / 213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865)
def q11EdgeS002G013082P05LogH2 : Rat := ((484321914688498143017273012628764181695786955712636255784006590414483552 : Rat) / 2411449476330634409101236095370193734637590660595107012987947605447661985)
def q11EdgeS002G013082P05LogH3 : Rat := ((781040341009423940626491936753965575124532915359 : Rat) / 5442308881406753397970052059167376870404546123333)
def q11EdgeS002G013082P05LogH4 : Rat := ((979487834510335824012980 : Rat) / 8773243245062704260548091)
def q11EdgeS002G013082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P05LogP1 : Rat := ((520336611485409328009 : Rat) / 88618618636997012732809)
def q11EdgeS002G013082P05LogP2 : Rat := ((270750189252117810603603090716148951904081 : Rat) / 7853259569129514282785067906446431270425030481)
def q11EdgeS002G013082P05LogP3 : Rat := ((140881236034480273565398777337561819543652833917600619234704729 : Rat) / 695945014814035904502521239645077556893965558613306497254818933751129)
def q11EdgeS002G013082P05LogP4 : Rat := ((73305664980057610805946872208317227205873983140410004617218671733893721355424454561 : Rat) / 61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361)
def q11EdgeS002G013082P05LogP5 : Rat := ((38143621318407813368746023378346600156816130799053541806740531729920455521216801304955109906420365099049 : Rat) / 5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049)
def q11EdgeS002G013082P05LogP6 : Rat := ((19847522666602943116211902433553734440044001193722174023406213178306086379130219580857740759278034098608084280340811814963441 : Rat) / 484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641)
theorem q11EdgeS002G013082P05LogH6_exact : hsum (q11EdgeS002G013082P05LogY ^ 2) 6 0 = q11EdgeS002G013082P05LogH6 := by
  have hBridge1 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt2 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge6 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge8 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082P05LogH5_exact : hsum (q11EdgeS002G013082P05LogY ^ 2) 5 1 = q11EdgeS002G013082P05LogH5 := by
  have hBridge1 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt2 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge6 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge8 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520336611485409328009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 88618618636997012732809 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH6)) = q11EdgeS002G013082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 5 0 q11EdgeS002G013082P05LogH6 q11EdgeS002G013082P05LogH5 q11EdgeS002G013082P05LogH6_exact hBridge32
theorem q11EdgeS002G013082P05LogH4_exact : hsum (q11EdgeS002G013082P05LogY ^ 2) 4 2 = q11EdgeS002G013082P05LogH4 := by
  have hBridge1 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt2 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge6 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge8 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P05LogH4 = N3.frac (979487834510335824012980) (8773243245062704260548091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (974804805006967140060899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520336611485409328009 : Int) * (1 : Int) * (974804805006967140060899 : Int) = (520336611485409328009 : Int) * 88618618636997012732809 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH5) = N3.frac (520336611485409328009) (974804805006967140060899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (974804805006967140060899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8773243245062704260548091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 974804805006967140060899 + (520336611485409328009 : Int) * 9) * (8773243245062704260548091 : Int) = (979487834510335824012980 : Int) * 9 * 974804805006967140060899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH5)) = N3.frac (979487834510335824012980) (8773243245062704260548091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8773243245062704260548091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8773243245062704260548091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (979487834510335824012980 : Int) * 8773243245062704260548091 = (979487834510335824012980 : Int) * 8773243245062704260548091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH5)) = q11EdgeS002G013082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 4 1 q11EdgeS002G013082P05LogH5 q11EdgeS002G013082P05LogH4 q11EdgeS002G013082P05LogH5_exact hBridge32
theorem q11EdgeS002G013082P05LogH3_exact : hsum (q11EdgeS002G013082P05LogY ^ 2) 3 3 = q11EdgeS002G013082P05LogH3 := by
  have hBridge1 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt2 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge6 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge8 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P05LogH3 = N3.frac (781040341009423940626491936753965575124532915359) (5442308881406753397970052059167376870404546123333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P05LogH4 = N3.frac (979487834510335824012980) (8773243245062704260548091) := rfl
  have hInt19 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8773243245062704260548091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (777472697343821913995721722738196695772078017619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520336611485409328009 : Int) * (979487834510335824012980 : Int) * (777472697343821913995721722738196695772078017619 : Int) = (509663380800289518681459145109839907493556820 : Int) * 88618618636997012732809 * 8773243245062704260548091 := rfl
  have hBridge23 : ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH4) = N3.frac (509663380800289518681459145109839907493556820) (777472697343821913995721722738196695772078017619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (777472697343821913995721722738196695772078017619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5442308881406753397970052059167376870404546123333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 777472697343821913995721722738196695772078017619 + (509663380800289518681459145109839907493556820 : Int) * 7) * (5442308881406753397970052059167376870404546123333 : Int) = (781040341009423940626491936753965575124532915359 : Int) * 7 * 777472697343821913995721722738196695772078017619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH4)) = N3.frac (781040341009423940626491936753965575124532915359) (5442308881406753397970052059167376870404546123333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5442308881406753397970052059167376870404546123333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5442308881406753397970052059167376870404546123333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (781040341009423940626491936753965575124532915359 : Int) * 5442308881406753397970052059167376870404546123333 = (781040341009423940626491936753965575124532915359 : Int) * 5442308881406753397970052059167376870404546123333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH4)) = q11EdgeS002G013082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 3 2 q11EdgeS002G013082P05LogH4 q11EdgeS002G013082P05LogH3 q11EdgeS002G013082P05LogH4_exact hBridge32
theorem q11EdgeS002G013082P05LogH2_exact : hsum (q11EdgeS002G013082P05LogY ^ 2) 2 4 = q11EdgeS002G013082P05LogH2 := by
  have hBridge1 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt2 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge6 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge8 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P05LogH2 = N3.frac (484321914688498143017273012628764181695786955712636255784006590414483552) (2411449476330634409101236095370193734637590660595107012987947605447661985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P05LogH3 = N3.frac (781040341009423940626491936753965575124532915359) (5442308881406753397970052059167376870404546123333) := rfl
  have hInt19 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5442308881406753397970052059167376870404546123333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (482289895266126881820247219074038746927518132119021402597589521089532397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520336611485409328009 : Int) * (781040341009423940626491936753965575124532915359 : Int) * (482289895266126881820247219074038746927518132119021402597589521089532397 : Int) = (406403884474252239405158710945086953653764718722970637283413864990231 : Int) * 88618618636997012732809 * 5442308881406753397970052059167376870404546123333 := rfl
  have hBridge23 : ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH3) = N3.frac (406403884474252239405158710945086953653764718722970637283413864990231) (482289895266126881820247219074038746927518132119021402597589521089532397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (482289895266126881820247219074038746927518132119021402597589521089532397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2411449476330634409101236095370193734637590660595107012987947605447661985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 482289895266126881820247219074038746927518132119021402597589521089532397 + (406403884474252239405158710945086953653764718722970637283413864990231 : Int) * 5) * (2411449476330634409101236095370193734637590660595107012987947605447661985 : Int) = (484321914688498143017273012628764181695786955712636255784006590414483552 : Int) * 5 * 482289895266126881820247219074038746927518132119021402597589521089532397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH3)) = N3.frac (484321914688498143017273012628764181695786955712636255784006590414483552) (2411449476330634409101236095370193734637590660595107012987947605447661985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2411449476330634409101236095370193734637590660595107012987947605447661985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2411449476330634409101236095370193734637590660595107012987947605447661985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (484321914688498143017273012628764181695786955712636255784006590414483552 : Int) * 2411449476330634409101236095370193734637590660595107012987947605447661985 = (484321914688498143017273012628764181695786955712636255784006590414483552 : Int) * 2411449476330634409101236095370193734637590660595107012987947605447661985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH3)) = q11EdgeS002G013082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 2 3 q11EdgeS002G013082P05LogH3 q11EdgeS002G013082P05LogH2 q11EdgeS002G013082P05LogH3_exact hBridge32
theorem q11EdgeS002G013082P05LogH1_exact : hsum (q11EdgeS002G013082P05LogY ^ 2) 1 5 = q11EdgeS002G013082P05LogH1 := by
  have hBridge1 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt2 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge6 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge8 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P05LogH1 = N3.frac (71485117592400687011736006205907015594918320019217232702558428060817458003678055244251953929923) (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P05LogH2 = N3.frac (484321914688498143017273012628764181695786955712636255784006590414483552) (2411449476330634409101236095370193734637590660595107012987947605447661985) := rfl
  have hInt19 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2411449476330634409101236095370193734637590660595107012987947605447661985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520336611485409328009 : Int) * (484321914688498143017273012628764181695786955712636255784006590414483552 : Int) * (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 : Int) = (252010423957138619566377264016470224161593409534600963449277745887901935265644033757103407968 : Int) * 88618618636997012732809 * 2411449476330634409101236095370193734637590660595107012987947605447661985 := rfl
  have hBridge23 : ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH2) = N3.frac (252010423957138619566377264016470224161593409534600963449277745887901935265644033757103407968) (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 + (252010423957138619566377264016470224161593409534600963449277745887901935265644033757103407968 : Int) * 3) * (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 : Int) = (71485117592400687011736006205907015594918320019217232702558428060817458003678055244251953929923 : Int) * 3 * 213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH2)) = N3.frac (71485117592400687011736006205907015594918320019217232702558428060817458003678055244251953929923) (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71485117592400687011736006205907015594918320019217232702558428060817458003678055244251953929923 : Int) * 213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 = (71485117592400687011736006205907015594918320019217232702558428060817458003678055244251953929923 : Int) * 213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH2)) = q11EdgeS002G013082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 1 4 q11EdgeS002G013082P05LogH2 q11EdgeS002G013082P05LogH1 q11EdgeS002G013082P05LogH2_exact hBridge32
theorem q11EdgeS002G013082P05LogH0_exact : hsum (q11EdgeS002G013082P05LogY ^ 2) 0 6 = q11EdgeS002G013082P05LogH0 := by
  have hBridge1 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt2 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge6 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge8 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P05LogH0 = N3.frac (18974934999325576626241262749820938908364276847149588740384165697240396525657464060234087763714469271068451093917078092) (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P05LogH1 = N3.frac (71485117592400687011736006205907015594918320019217232702558428060817458003678055244251953929923) (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865) := rfl
  have hInt19 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (520336611485409328009 : Int) * (71485117592400687011736006205907015594918320019217232702558428060817458003678055244251953929923 : Int) * (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 : Int) = (37196323859665795726929992143293333744702725586880934813019072378994523527329436073645782384516584627962150107113307 : Int) * 88618618636997012732809 * 213699321505330645176508886825671636112270179829047895217327450944788668205237233631484551565865 := rfl
  have hBridge23 : ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH1) = N3.frac (37196323859665795726929992143293333744702725586880934813019072378994523527329436073645782384516584627962150107113307) (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 + (37196323859665795726929992143293333744702725586880934813019072378994523527329436073645782384516584627962150107113307 : Int) * 1) * (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 : Int) = (18974934999325576626241262749820938908364276847149588740384165697240396525657464060234087763714469271068451093917078092 : Int) * 1 * 18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH1)) = N3.frac (18974934999325576626241262749820938908364276847149588740384165697240396525657464060234087763714469271068451093917078092) (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18974934999325576626241262749820938908364276847149588740384165697240396525657464060234087763714469271068451093917078092 : Int) * 18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 = (18974934999325576626241262749820938908364276847149588740384165697240396525657464060234087763714469271068451093917078092 : Int) * 18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P05LogY ^ 2) * q11EdgeS002G013082P05LogH1)) = q11EdgeS002G013082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 0 5 q11EdgeS002G013082P05LogH1 q11EdgeS002G013082P05LogH0 q11EdgeS002G013082P05LogH1_exact hBridge32
theorem q11EdgeS002G013082P05LogP0_exact : (q11EdgeS002G013082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P05LogP0 := by
  have hBridge1 : q11EdgeS002G013082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082P05LogP1_exact : (q11EdgeS002G013082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P05LogP1 := by
  have hBridge1 : q11EdgeS002G013082P05LogP1 = N3.frac (520336611485409328009) (88618618636997012732809) := rfl
  have hBridge2 : q11EdgeS002G013082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt4 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge8 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge10 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (520336611485409328009 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 1 * 88618618636997012732809 := rfl
  have hBridge15 : (q11EdgeS002G013082P05LogP0 * (q11EdgeS002G013082P05LogY ^ 2)) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (520336611485409328009 : Int) * 88618618636997012732809 = (520336611485409328009 : Int) * 88618618636997012732809 := rfl
  have hBridge19 : (q11EdgeS002G013082P05LogP0 * (q11EdgeS002G013082P05LogY ^ 2)) = q11EdgeS002G013082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 0 q11EdgeS002G013082P05LogP0 q11EdgeS002G013082P05LogP1 q11EdgeS002G013082P05LogP0_exact hBridge19
theorem q11EdgeS002G013082P05LogP2_exact : (q11EdgeS002G013082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P05LogP2 := by
  have hBridge1 : q11EdgeS002G013082P05LogP2 = N3.frac (270750189252117810603603090716148951904081) (7853259569129514282785067906446431270425030481) := rfl
  have hBridge2 : q11EdgeS002G013082P05LogP1 = N3.frac (520336611485409328009) (88618618636997012732809) := rfl
  have hBridge3 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt4 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge8 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge10 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge9.trans hBridge8
  have hInt11 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7853259569129514282785067906446431270425030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (520336611485409328009 : Int) * (520336611485409328009 : Int) * (7853259569129514282785067906446431270425030481 : Int) = (270750189252117810603603090716148951904081 : Int) * 88618618636997012732809 * 88618618636997012732809 := rfl
  have hBridge15 : (q11EdgeS002G013082P05LogP1 * (q11EdgeS002G013082P05LogY ^ 2)) = N3.frac (270750189252117810603603090716148951904081) (7853259569129514282785067906446431270425030481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7853259569129514282785067906446431270425030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7853259569129514282785067906446431270425030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270750189252117810603603090716148951904081 : Int) * 7853259569129514282785067906446431270425030481 = (270750189252117810603603090716148951904081 : Int) * 7853259569129514282785067906446431270425030481 := rfl
  have hBridge19 : (q11EdgeS002G013082P05LogP1 * (q11EdgeS002G013082P05LogY ^ 2)) = q11EdgeS002G013082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 1 q11EdgeS002G013082P05LogP1 q11EdgeS002G013082P05LogP2 q11EdgeS002G013082P05LogP1_exact hBridge19
theorem q11EdgeS002G013082P05LogP3_exact : (q11EdgeS002G013082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P05LogP3 := by
  have hBridge1 : q11EdgeS002G013082P05LogP3 = N3.frac (140881236034480273565398777337561819543652833917600619234704729) (695945014814035904502521239645077556893965558613306497254818933751129) := rfl
  have hBridge2 : q11EdgeS002G013082P05LogP2 = N3.frac (270750189252117810603603090716148951904081) (7853259569129514282785067906446431270425030481) := rfl
  have hBridge3 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt4 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge8 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge10 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge9.trans hBridge8
  have hInt11 : (7853259569129514282785067906446431270425030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (695945014814035904502521239645077556893965558613306497254818933751129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (270750189252117810603603090716148951904081 : Int) * (520336611485409328009 : Int) * (695945014814035904502521239645077556893965558613306497254818933751129 : Int) = (140881236034480273565398777337561819543652833917600619234704729 : Int) * 7853259569129514282785067906446431270425030481 * 88618618636997012732809 := rfl
  have hBridge15 : (q11EdgeS002G013082P05LogP2 * (q11EdgeS002G013082P05LogY ^ 2)) = N3.frac (140881236034480273565398777337561819543652833917600619234704729) (695945014814035904502521239645077556893965558613306497254818933751129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (695945014814035904502521239645077556893965558613306497254818933751129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (695945014814035904502521239645077556893965558613306497254818933751129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140881236034480273565398777337561819543652833917600619234704729 : Int) * 695945014814035904502521239645077556893965558613306497254818933751129 = (140881236034480273565398777337561819543652833917600619234704729 : Int) * 695945014814035904502521239645077556893965558613306497254818933751129 := rfl
  have hBridge19 : (q11EdgeS002G013082P05LogP2 * (q11EdgeS002G013082P05LogY ^ 2)) = q11EdgeS002G013082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 2 q11EdgeS002G013082P05LogP2 q11EdgeS002G013082P05LogP3 q11EdgeS002G013082P05LogP2_exact hBridge19
theorem q11EdgeS002G013082P05LogP4_exact : (q11EdgeS002G013082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P05LogP4 := by
  have hBridge1 : q11EdgeS002G013082P05LogP4 = N3.frac (73305664980057610805946872208317227205873983140410004617218671733893721355424454561) (61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361) := rfl
  have hBridge2 : q11EdgeS002G013082P05LogP3 = N3.frac (140881236034480273565398777337561819543652833917600619234704729) (695945014814035904502521239645077556893965558613306497254818933751129) := rfl
  have hBridge3 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt4 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge8 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge10 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge9.trans hBridge8
  have hInt11 : (695945014814035904502521239645077556893965558613306497254818933751129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140881236034480273565398777337561819543652833917600619234704729 : Int) * (520336611485409328009 : Int) * (61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361 : Int) = (73305664980057610805946872208317227205873983140410004617218671733893721355424454561 : Int) * 695945014814035904502521239645077556893965558613306497254818933751129 * 88618618636997012732809 := rfl
  have hBridge15 : (q11EdgeS002G013082P05LogP3 * (q11EdgeS002G013082P05LogY ^ 2)) = N3.frac (73305664980057610805946872208317227205873983140410004617218671733893721355424454561) (61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73305664980057610805946872208317227205873983140410004617218671733893721355424454561 : Int) * 61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361 = (73305664980057610805946872208317227205873983140410004617218671733893721355424454561 : Int) * 61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361 := rfl
  have hBridge19 : (q11EdgeS002G013082P05LogP3 * (q11EdgeS002G013082P05LogY ^ 2)) = q11EdgeS002G013082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 3 q11EdgeS002G013082P05LogP3 q11EdgeS002G013082P05LogP4 q11EdgeS002G013082P05LogP3_exact hBridge19
theorem q11EdgeS002G013082P05LogP5_exact : (q11EdgeS002G013082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P05LogP5 := by
  have hBridge1 : q11EdgeS002G013082P05LogP5 = N3.frac (38143621318407813368746023378346600156816130799053541806740531729920455521216801304955109906420365099049) (5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049) := rfl
  have hBridge2 : q11EdgeS002G013082P05LogP4 = N3.frac (73305664980057610805946872208317227205873983140410004617218671733893721355424454561) (61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361) := rfl
  have hBridge3 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt4 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge8 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge10 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge9.trans hBridge8
  have hInt11 : (61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73305664980057610805946872208317227205873983140410004617218671733893721355424454561 : Int) * (520336611485409328009 : Int) * (5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049 : Int) = (38143621318407813368746023378346600156816130799053541806740531729920455521216801304955109906420365099049 : Int) * 61673685860124284322224786962675796857798031696694919254639956982622992267023732649779091361 * 88618618636997012732809 := rfl
  have hBridge15 : (q11EdgeS002G013082P05LogP4 * (q11EdgeS002G013082P05LogY ^ 2)) = N3.frac (38143621318407813368746023378346600156816130799053541806740531729920455521216801304955109906420365099049) (5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38143621318407813368746023378346600156816130799053541806740531729920455521216801304955109906420365099049 : Int) * 5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049 = (38143621318407813368746023378346600156816130799053541806740531729920455521216801304955109906420365099049 : Int) * 5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049 := rfl
  have hBridge19 : (q11EdgeS002G013082P05LogP4 * (q11EdgeS002G013082P05LogY ^ 2)) = q11EdgeS002G013082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 4 q11EdgeS002G013082P05LogP4 q11EdgeS002G013082P05LogP5 q11EdgeS002G013082P05LogP4_exact hBridge19
theorem q11EdgeS002G013082P05LogP6_exact : (q11EdgeS002G013082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P05LogP6 := by
  have hBridge1 : q11EdgeS002G013082P05LogP6 = N3.frac (19847522666602943116211902433553734440044001193722174023406213178306086379130219580857740759278034098608084280340811814963441) (484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641) := rfl
  have hBridge2 : q11EdgeS002G013082P05LogP5 = N3.frac (38143621318407813368746023378346600156816130799053541806740531729920455521216801304955109906420365099049) (5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049) := rfl
  have hBridge3 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hInt4 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge8 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge10 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge9.trans hBridge8
  have hInt11 : (5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38143621318407813368746023378346600156816130799053541806740531729920455521216801304955109906420365099049 : Int) * (520336611485409328009 : Int) * (484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641 : Int) = (19847522666602943116211902433553734440044001193722174023406213178306086379130219580857740759278034098608084280340811814963441 : Int) * 5465436847176309041995478429344197857033066124549122021809854725789726407541164393697097252909077254383979493163049 * 88618618636997012732809 := rfl
  have hBridge15 : (q11EdgeS002G013082P05LogP5 * (q11EdgeS002G013082P05LogY ^ 2)) = N3.frac (19847522666602943116211902433553734440044001193722174023406213178306086379130219580857740759278034098608084280340811814963441) (484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19847522666602943116211902433553734440044001193722174023406213178306086379130219580857740759278034098608084280340811814963441 : Int) * 484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641 = (19847522666602943116211902433553734440044001193722174023406213178306086379130219580857740759278034098608084280340811814963441 : Int) * 484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641 := rfl
  have hBridge19 : (q11EdgeS002G013082P05LogP5 * (q11EdgeS002G013082P05LogY ^ 2)) = q11EdgeS002G013082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05LogY ^ 2) 5 q11EdgeS002G013082P05LogP5 q11EdgeS002G013082P05LogP6 q11EdgeS002G013082P05LogP5_exact hBridge19
def q11EdgeS002G013082P05LogPositive : QI := ⟨((930958082221 : Rat) / 1099511627776), ((930958082223 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P05LogPositive_exact : logPos q11EdgeS002G013082P05LogArgument q11EdgeS002G013082P05LogK = q11EdgeS002G013082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082P05LogArgument q11EdgeS002G013082P05LogK q11EdgeS002G013082P05LogDown q11EdgeS002G013082P05LogUp q11EdgeS002G013082P05LogY q11EdgeS002G013082P05LogH0 q11EdgeS002G013082P05LogP6 q11EdgeS002G013082P05LogPositive
    q11EdgeS002G013082P05LogDown_exact q11EdgeS002G013082P05LogUp_exact q11EdgeS002G013082P05LogY_exact q11EdgeS002G013082P05LogH0_exact q11EdgeS002G013082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P05LogDown = N3.frac (160249841475) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G013082P05LogUp = N3.frac (1281998731801) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P05LogY = N3.frac (22810888003) (297688794947) := rfl
  have hBridge7 : q11EdgeS002G013082P05LogH0 = N3.frac (18974934999325576626241262749820938908364276847149588740384165697240396525657464060234087763714469271068451093917078092) (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785) := rfl
  have hBridge8 : q11EdgeS002G013082P05LogP6 = N3.frac (19847522666602943116211902433553734440044001193722174023406213178306086379130219580857740759278034098608084280340811814963441) (484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (160249841475 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160249841474 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (297688794947 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297688794946 rfl
  have hInt15 : (0 : Int) * 297688794947 ≤ (22810888003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22810888003 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G013082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22810888003 : Int) * (18974934999325576626241262749820938908364276847149588740384165697240396525657464060234087763714469271068451093917078092 : Int) * (5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395 : Int) = (432835117133820608954584035443461245743002599086415218544413046914345091314082728618997421940963485812927486050025302925616930276 : Int) * 297688794947 * 18937738675465910830514332757677645574619574121562707805571146624861402002130134624160441981329952686440488943809964785 := rfl
  have hBridge21 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0) = N3.frac (432835117133820608954584035443461245743002599086415218544413046914345091314082728618997421940963485812927486050025302925616930276) (5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (432835117133820608954584035443461245743002599086415218544413046914345091314082728618997421940963485812927486050025302925616930276 : Int) * (5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395 : Int) = (865670234267641217909168070886922491486005198172830437088826093828690182628165457237994843881926971625854972100050605851233860552 : Int) * 1 * 5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0)) = N3.frac (865670234267641217909168070886922491486005198172830437088826093828690182628165457237994843881926971625854972100050605851233860552) (5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (144182431277610098173949313374766984184879452025386910358235808618308200063529653399831264401151258721317180497602026301234636196791305836415682539027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22810888003 : Int) * (19847522666602943116211902433553734440044001193722174023406213178306086379130219580857740759278034098608084280340811814963441 : Int) * (144182431277610098173949313374766984184879452025386910358235808618308200063529653399831264401151258721317180497602026301234636196791305836415682539027 : Int) = (452739616684883643894089520027357385594247629621994818345595029384682805647583235411743527135499418961364068709239112981230212190498323 : Int) * 297688794947 * 484339463644508654573674068139419590167203607056317660636909913361248364996995660332704273934074627296009363551256682568288270214908774641 := rfl
  have hBridge31 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) = N3.frac (452739616684883643894089520027357385594247629621994818345595029384682805647583235411743527135499418961364068709239112981230212190498323) (144182431277610098173949313374766984184879452025386910358235808618308200063529653399831264401151258721317180497602026301234636196791305836415682539027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (297688794947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22810888003 : Int) * (22810888003 : Int) * (88618618636997012732809 : Int) = (520336611485409328009 : Int) * 297688794947 * 297688794947 := rfl
  have hBridge36 : (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) = N3.frac (520336611485409328009) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G013082P05LogY ^ 2) = (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogY) := pow_two q11EdgeS002G013082P05LogY
  have hBridge38 : (q11EdgeS002G013082P05LogY ^ 2) = N3.frac (520336611485409328009) (88618618636997012732809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 88618618636997012732809 - (520336611485409328009 : Int) * 1) * (88618618636997012732809 : Int) = (88098282025511603404800 : Int) * 1 * 88618618636997012732809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2)) = N3.frac (88098282025511603404800) (88618618636997012732809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (144182431277610098173949313374766984184879452025386910358235808618308200063529653399831264401151258721317180497602026301234636196791305836415682539027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88618618636997012732809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (143335843970330650981646471248290940195532836141290959933282020133857356911590809301092086689127412991075238239209788862192761063476863520792274534400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (88098282025511603404800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (452739616684883643894089520027357385594247629621994818345595029384682805647583235411743527135499418961364068709239112981230212190498323 : Int) * 88618618636997012732809 * (143335843970330650981646471248290940195532836141290959933282020133857356911590809301092086689127412991075238239209788862192761063476863520792274534400 : Int) = (452739616684883643894089520027357385594247629621994818345595029384682805647583235411743527135499418961364068709239112981230212190498323 : Int) * 144182431277610098173949313374766984184879452025386910358235808618308200063529653399831264401151258721317180497602026301234636196791305836415682539027 * (88098282025511603404800 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2))) = N3.frac (452739616684883643894089520027357385594247629621994818345595029384682805647583235411743527135499418961364068709239112981230212190498323) (143335843970330650981646471248290940195532836141290959933282020133857356911590809301092086689127412991075238239209788862192761063476863520792274534400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143335843970330650981646471248290940195532836141290959933282020133857356911590809301092086689127412991075238239209788862192761063476863520792274534400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (71667921985165325490823235624145470097766418070645479966641010066928678455795404650546043344563706495537619119604894431096380531738431760396137267200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (452739616684883643894089520027357385594247629621994818345595029384682805647583235411743527135499418961364068709239112981230212190498323 : Int) * (71667921985165325490823235624145470097766418070645479966641010066928678455795404650546043344563706495537619119604894431096380531738431760396137267200 : Int) = (452739616684883643894089520027357385594247629621994818345595029384682805647583235411743527135499418961364068709239112981230212190498323 : Int) * 1 * 143335843970330650981646471248290940195532836141290959933282020133857356911590809301092086689127412991075238239209788862192761063476863520792274534400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2)))) = N3.frac (452739616684883643894089520027357385594247629621994818345595029384682805647583235411743527135499418961364068709239112981230212190498323) (71667921985165325490823235624145470097766418070645479966641010066928678455795404650546043344563706495537619119604894431096380531738431760396137267200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G013082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G013082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G013082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G013082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1281998731801 : Int) * 137438953472 - (160249841475 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G013082P05LogUp - q11EdgeS002G013082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1281998731800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (160249841475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1281998731800 : Int) = (1 : Int) * 1099511627776 * (160249841475 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G013082P05LogUp - q11EdgeS002G013082P05LogDown) / q11EdgeS002G013082P05LogDown) = N3.frac (1) (1281998731800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (71667921985165325490823235624145470097766418070645479966641010066928678455795404650546043344563706495537619119604894431096380531738431760396137267200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((865670234267641217909168070886922491486005198172830437088826093828690182628165457237994843881926971625854972100050605851233860552 : Int) * 71667921985165325490823235624145470097766418070645479966641010066928678455795404650546043344563706495537619119604894431096380531738431760396137267200 - (452739616684883643894089520027357385594247629621994818345595029384682805647583235411743527135499418961364068709239112981230212190498323 : Int) * 5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395) * (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 : Int) = (2542135347986607256687269406000541754035905166833393389133928651889188013386969415787657093676171724338684446357136764449845190343081743258965715135707 : Int) * 5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395 * 71667921985165325490823235624145470097766418070645479966641010066928678455795404650546043344563706495537619119604894431096380531738431760396137267200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2))))) = N3.frac (2542135347986607256687269406000541754035905166833393389133928651889188013386969415787657093676171724338684446357136764449845190343081743258965715135707) (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G013082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2542135347986607256687269406000541754035905166833393389133928651889188013386969415787657093676171724338684446357136764449845190343081743258965715135707 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200) * (315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000 : Int) = (267360456847895268037929067758105636073122441629765788469120381620442571687605256561102948816536724904546035432888206494737552612712952337904658210240774269801577263 : Int) * 16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2))))) + ((q11EdgeS002G013082P05LogK : Rat) * L2.lo)) = N3.frac (267360456847895268037929067758105636073122441629765788469120381620442571687605256561102948816536724904546035432888206494737552612712952337904658210240774269801577263) (315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (71667921985165325490823235624145470097766418070645479966641010066928678455795404650546043344563706495537619119604894431096380531738431760396137267200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((865670234267641217909168070886922491486005198172830437088826093828690182628165457237994843881926971625854972100050605851233860552 : Int) * 71667921985165325490823235624145470097766418070645479966641010066928678455795404650546043344563706495537619119604894431096380531738431760396137267200 + (452739616684883643894089520027357385594247629621994818345595029384682805647583235411743527135499418961364068709239112981230212190498323 : Int) * 5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395) * (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 : Int) = (2542135347986816422390177822244020823394157805945537931538814013495263678290545139243866277130931949848221047088696914649588858813279071616997725360933 : Int) * 5637552605320642908913567674844825673388668388206348575134745411828037032907052903341202725009022687622994500512265211817155941395 * 71667921985165325490823235624145470097766418070645479966641010066928678455795404650546043344563706495537619119604894431096380531738431760396137267200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2))))) = N3.frac (2542135347986816422390177822244020823394157805945537931538814013495263678290545139243866277130931949848221047088696914649588858813279071616997725360933) (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1281998731800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2542135347986816422390177822244020823394157805945537931538814013495263678290545139243866277130931949848221047088696914649588858813279071616997725360933 : Int) * 1281998731800 + (1 : Int) * 16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200) * (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 : Int) = (2542135347999730077893821425917342466089699826287951535925126173084479641136991790247713033412314517759271625087770400173475810456816776950343654757157 : Int) * 16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 * 1281998731800 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2))))) + ((q11EdgeS002G013082P05LogUp - q11EdgeS002G013082P05LogDown) / q11EdgeS002G013082P05LogDown)) = N3.frac (2542135347999730077893821425917342466089699826287951535925126173084479641136991790247713033412314517759271625087770400173475810456816776950343654757157) (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G013082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2542135347999730077893821425917342466089699826287951535925126173084479641136991790247713033412314517759271625087770400173475810456816776950343654757157 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200) * (315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000 : Int) = (267360456848145565989114433623724797721723493473098761002990726998738674852703760585332312533795779696852235741558781673343582316432353970308245618769704509224404177 : Int) * 16555289978573190188380167429177603592584042574319105872294073325460524723288738474276136012594216200469190016628730613583263902831577736651507708723200 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2))))) + ((q11EdgeS002G013082P05LogUp - q11EdgeS002G013082P05LogDown) / q11EdgeS002G013082P05LogDown)) + ((q11EdgeS002G013082P05LogK : Rat) * L2.hi)) = N3.frac (267360456848145565989114433623724797721723493473098761002990726998738674852703760585332312533795779696852235741558781673343582316432353970308245618769704509224404177) (315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (930958082221 : Int) * 315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000 ≤ (267360456847895268037929067758105636073122441629765788469120381620442571687605256561102948816536724904546035432888206494737552612712952337904658210240774269801577263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141763694467694713362095459627611412393607364003192366918886662834560052727283291615215607521661323768586459341322692190899105937729892943716806276110016973360857088 rfl
  have hInt114 : (267360456847895268037929067758105636073122441629765788469120381620442571687605256561102948816536724904546035432888206494737552612712952337904658210240774269801577263 : Int) * 1099511627776 < ((930958082221 : Int)+1) * 315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174003402596765853890639057072706038941995254678126028167288746968077519051753010460668944720507411744513020651138142571354920529242033490828857723889983026639142911 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2))))) + ((q11EdgeS002G013082P05LogK : Rat) * L2.lo))) = N3.frac (930958082221) 1099511627776 := root129_rdn_cert (930958082221 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((930958082223 : Int)-1) * 315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000 < (267360456848145565989114433623724797721723493473098761002990726998738674852703760585332312533795779696852235741558781673343582316432353970308245618769704509224404177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101202105140053557726392641277108186546806709210356712058378145407004312011161234279588615043256490659384740532159507573771369867537945442712735411851843917003620351 rfl
  have hInt118 : (267360456848145565989114433623724797721723493473098761002990726998738674852703760585332312533795779696852235741558781673343582316432353970308245618769704509224404177 : Int) * 1099511627776 ≤ (930958082223 : Int) * 315767097064460567252734516700317451335602618681318395086175409802637571779036302075884552242168735513099479992460834762254026466971926434545664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214564991924407009526341875423209264788795909470961683027797264395633259767875067796295937198912244853714739460301327188482656599433980991832928588148156082996379648 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2))))) + ((q11EdgeS002G013082P05LogUp - q11EdgeS002G013082P05LogDown) / q11EdgeS002G013082P05LogDown)) + ((q11EdgeS002G013082P05LogK : Rat) * L2.hi))) = N3.frac (930958082223) 1099511627776 := root129_rup_cert (930958082223 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G013082P05LogPositive.lo = N3.frac (930958082221) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G013082P05LogPositive.hi = N3.frac (930958082223) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (930958082221 : Int) * 1099511627776 = (930958082221 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2))))) + ((q11EdgeS002G013082P05LogK : Rat) * L2.lo))) = q11EdgeS002G013082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (930958082223 : Int) * 1099511627776 = (930958082223 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G013082P05LogY * q11EdgeS002G013082P05LogP6) / ((1 : Rat) - (q11EdgeS002G013082P05LogY ^ 2))))) + ((q11EdgeS002G013082P05LogUp - q11EdgeS002G013082P05LogDown) / q11EdgeS002G013082P05LogDown)) + ((q11EdgeS002G013082P05LogK : Rat) * L2.hi))) = q11EdgeS002G013082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G013082P05LogValue : QI := ⟨((930958082221 : Rat) / 1099511627776), ((930958082223 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P05LogValue_exact : logI q11EdgeS002G013082P05LogArgument = q11EdgeS002G013082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082P05LogArgument q11EdgeS002G013082P05LogK q11EdgeS002G013082P05LogPositive q11EdgeS002G013082P05LogValue q11EdgeS002G013082P05LogK_exact q11EdgeS002G013082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P05LogArgument = N3.frac (3595081024351327430651368247117248679369) (1541668213477669505672646981510006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1541668213477669505672646981510006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1541668213477669505672646981510006249999 rfl
  have hInt7 : (0 : Int) * 1541668213477669505672646981510006250000 < (3595081024351327430651368247117248679369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3595081024351327430651368247117248679368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P05LogPositive.lo = N3.frac (930958082221) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082P05LogPositive.hi = N3.frac (930958082223) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082P05LogValue.lo = N3.frac (930958082221) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082P05LogValue.hi = N3.frac (930958082223) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (930958082221 : Int) * 1099511627776 = (930958082221 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082P05LogPositive.lo = q11EdgeS002G013082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (930958082223 : Int) * 1099511627776 = (930958082223 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082P05LogPositive.hi = q11EdgeS002G013082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082P05AtanMagnitude : Rat := ((59613649613011347037 : Rat) / 6426025534375000000)
def q11EdgeS002G013082P05AtanReduced : Rat := ((6426025534375000000 : Rat) / 59613649613011347037)
def q11EdgeS002G013082P05AtanRatio : Rat := ((6426025534375000000 : Rat) / 59613649613011347037)
def q11EdgeS002G013082P05AtanDown : Rat := ((29630335675 : Rat) / 274877906944)
def q11EdgeS002G013082P05AtanUp : Rat := ((118521342701 : Rat) / 1099511627776)
def q11EdgeS002G013082P05AtanIndex : Nat := 0
theorem q11EdgeS002G013082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082P05AtanArgument = q11EdgeS002G013082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082P05AtanArgument = N3.frac (59613649613011347037) (6426025534375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6426025534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6426025534374999999 rfl
  have hInt5 : (0 : Int) * 6426025534375000000 ≤ (59613649613011347037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59613649613011347037 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082P05AtanMagnitude = N3.frac (59613649613011347037) (6426025534375000000) := rfl
  have hInt8 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59613649613011347037 : Int) * 6426025534375000000 = (59613649613011347037 : Int) * 6426025534375000000 := rfl
  have hBridge11 : q11EdgeS002G013082P05AtanArgument = q11EdgeS002G013082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082P05AtanMagnitude = q11EdgeS002G013082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G013082P05AtanMagnitude = N3.frac (59613649613011347037) (6426025534375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6426025534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6426025534374999999 rfl
  have hInt5 : (1 : Int) * 6426025534375000000 < (59613649613011347037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53187624078636347036 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6426025534375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6426025534375000000 * (59613649613011347037 : Int) = (6426025534375000000 : Int) * 1 * (59613649613011347037 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082P05AtanMagnitude) = N3.frac (6426025534375000000) (59613649613011347037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082P05AtanReduced = N3.frac (6426025534375000000) (59613649613011347037) := rfl
  have hInt14 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6426025534375000000 : Int) * 59613649613011347037 = (6426025534375000000 : Int) * 59613649613011347037 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082P05AtanMagnitude) = q11EdgeS002G013082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082P05AtanIndex_exact : atIdx q11EdgeS002G013082P05AtanReduced = q11EdgeS002G013082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G013082P05AtanReduced = N3.frac (6426025534375000000) (59613649613011347037) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (59613649613011347037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59613649613011347036 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6426025534375000000 : Int) * 8 < (1 : Int) * 59613649613011347037 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8205445338011347036 rfl
  have hBridge13 : q11EdgeS002G013082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082P05AtanIndex]
theorem q11EdgeS002G013082P05AtanRatio_exact : (q11EdgeS002G013082P05AtanReduced - (q11EdgeS002G013082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082P05AtanReduced * ((q11EdgeS002G013082P05AtanIndex : Rat) / 4)) = q11EdgeS002G013082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G013082P05AtanReduced = N3.frac (6426025534375000000) (59613649613011347037) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6426025534375000000 : Int) * 1 - (0 : Int) * 59613649613011347037) * (59613649613011347037 : Int) = (6426025534375000000 : Int) * 59613649613011347037 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082P05AtanReduced - ((q11EdgeS002G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (6426025534375000000) (59613649613011347037) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6426025534375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59613649613011347037 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082P05AtanReduced * ((q11EdgeS002G013082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082P05AtanReduced * ((q11EdgeS002G013082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6426025534375000000 : Int) * 1 * (59613649613011347037 : Int) = (6426025534375000000 : Int) * 59613649613011347037 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P05AtanReduced - ((q11EdgeS002G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P05AtanReduced * ((q11EdgeS002G013082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6426025534375000000) (59613649613011347037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082P05AtanRatio = N3.frac (6426025534375000000) (59613649613011347037) := rfl
  have hInt35 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (59613649613011347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6426025534375000000 : Int) * 59613649613011347037 = (6426025534375000000 : Int) * 59613649613011347037 := rfl
  have hBridge38 : ((q11EdgeS002G013082P05AtanReduced - ((q11EdgeS002G013082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P05AtanReduced * ((q11EdgeS002G013082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082P05AtanDown_exact : rdn q11EdgeS002G013082P05AtanRatio = q11EdgeS002G013082P05AtanDown := by
  have hBridge1 : q11EdgeS002G013082P05AtanRatio = N3.frac (6426025534375000000) (59613649613011347037) := rfl
  have hInt2 : 0 < (59613649613011347037 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (118521342700 : Int) * 59613649613011347037 ≤ (6426025534375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49356251639093420100 rfl
  have hInt4 : (6426025534375000000 : Int) * 1099511627776 < ((118521342700 : Int)+1) * 59613649613011347037 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10257397973917926936 rfl
  have hBridge5 : (rdn q11EdgeS002G013082P05AtanRatio) = N3.frac (118521342700) 1099511627776 := root129_rdn_cert (118521342700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118521342700 : Int) * 274877906944 = (29630335675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082P05AtanRatio) = q11EdgeS002G013082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082P05AtanUp_exact : rup q11EdgeS002G013082P05AtanRatio = q11EdgeS002G013082P05AtanUp := by
  have hBridge1 : q11EdgeS002G013082P05AtanRatio = N3.frac (6426025534375000000) (59613649613011347037) := rfl
  have hInt2 : 0 < (59613649613011347037 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((118521342701 : Int)-1) * 59613649613011347037 < (6426025534375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49356251639093420099 rfl
  have hInt4 : (6426025534375000000 : Int) * 1099511627776 ≤ (118521342701 : Int) * 59613649613011347037 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10257397973917926937 rfl
  have hBridge5 : (rup q11EdgeS002G013082P05AtanRatio) = N3.frac (118521342701) 1099511627776 := root129_rup_cert (118521342701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P05AtanUp = N3.frac (118521342701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118521342701 : Int) * 1099511627776 = (118521342701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082P05AtanRatio) = q11EdgeS002G013082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082P05AtanH0 : Rat := ((1700035062450615593898924327773981495413791466508613334597566010869919770791722873812668805576499454382925319398689593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS002G013082P05AtanH1 : Rat := ((7476826865446009541640923551383503094346787238355789377368049365884950487687520391697876607071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS002G013082P05AtanH2 : Rat := ((296473035734603354487947494981761871034675617932090366320369605719585133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G013082P05AtanH3 : Rat := ((560130733669613807612456459401381506411548342479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G013082P05AtanH4 : Rat := ((823234889855138958259871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G013082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P05AtanP1 : Rat := ((877956792213177705625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G013082P05AtanP2 : Rat := ((770808128993252893158335444175539156640625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G013082P05AtanP3 : Rat := ((676736232342757608137891627497138652668045329034995920166015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G013082P05AtanP4 : Rat := ((594145171722079191398472412409395406450376497218427161799221811139101880035400390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G013082P05AtanP5 : Rat := ((521633789074064266966041305076335365714002347630592821353358226227654504966139779897742524051666259765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G013082P05AtanP6 : Rat := ((457971928165470808558621410769930878003566129352180384897376919440346224920351236076484961050027000072797389090061187744140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G013082P05AtanH6_exact : hsum (-q11EdgeS002G013082P05AtanDown ^ 2) 6 0 = q11EdgeS002G013082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge8 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (-877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082P05AtanH5_exact : hsum (-q11EdgeS002G013082P05AtanDown ^ 2) 5 1 = q11EdgeS002G013082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge8 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (-877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-877956792213177705625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH6)) = q11EdgeS002G013082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P05AtanDown ^ 2) 5 0 q11EdgeS002G013082P05AtanH6 q11EdgeS002G013082P05AtanH5 q11EdgeS002G013082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8462354326b0db97 : q11EdgeS002G013082P05AtanH4 = N3.frac (823234889855138958259871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanH4_exact : hsum (-q11EdgeS002G013082P05AtanDown ^ 2) 4 2 = q11EdgeS002G013082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge8 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (-877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P05AtanH4 = N3.frac (823234889855138958259871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8462354326b0db97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-877956792213177705625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-877956792213177705625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH5) = N3.frac (-877956792213177705625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-877956792213177705625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823234889855138958259871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH5)) = N3.frac (823234889855138958259871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823234889855138958259871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823234889855138958259871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH5)) = q11EdgeS002G013082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P05AtanDown ^ 2) 4 1 q11EdgeS002G013082P05AtanH5 q11EdgeS002G013082P05AtanH4 q11EdgeS002G013082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_326e3b6a557c8914 : q11EdgeS002G013082P05AtanH3 = N3.frac (560130733669613807612456459401381506411548342479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanH3_exact : hsum (-q11EdgeS002G013082P05AtanDown ^ 2) 3 3 = q11EdgeS002G013082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge8 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (-877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P05AtanH3 = N3.frac (560130733669613807612456459401381506411548342479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_326e3b6a557c8914
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P05AtanH4 = N3.frac (823234889855138958259871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8462354326b0db97
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-877956792213177705625 : Int) * (823234889855138958259871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-722764663135186469517826357231223942288474375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH4) = N3.frac (-722764663135186469517826357231223942288474375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-722764663135186469517826357231223942288474375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560130733669613807612456459401381506411548342479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH4)) = N3.frac (560130733669613807612456459401381506411548342479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560130733669613807612456459401381506411548342479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560130733669613807612456459401381506411548342479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH4)) = q11EdgeS002G013082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P05AtanDown ^ 2) 3 2 q11EdgeS002G013082P05AtanH4 q11EdgeS002G013082P05AtanH3 q11EdgeS002G013082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_93b9c0d68ba7cd78 : q11EdgeS002G013082P05AtanH2 = N3.frac (296473035734603354487947494981761871034675617932090366320369605719585133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanH2_exact : hsum (-q11EdgeS002G013082P05AtanDown ^ 2) 2 4 = q11EdgeS002G013082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge8 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (-877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P05AtanH2 = N3.frac (296473035734603354487947494981761871034675617932090366320369605719585133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_93b9c0d68ba7cd78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P05AtanH3 = N3.frac (560130733669613807612456459401381506411548342479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_326e3b6a557c8914
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-877956792213177705625 : Int) * (560130733669613807612456459401381506411548342479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-491770582152587911064073660622358774922607885007900270021444944744375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH3) = N3.frac (-491770582152587911064073660622358774922607885007900270021444944744375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-491770582152587911064073660622358774922607885007900270021444944744375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296473035734603354487947494981761871034675617932090366320369605719585133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH3)) = N3.frac (296473035734603354487947494981761871034675617932090366320369605719585133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296473035734603354487947494981761871034675617932090366320369605719585133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296473035734603354487947494981761871034675617932090366320369605719585133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH3)) = q11EdgeS002G013082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P05AtanDown ^ 2) 2 3 q11EdgeS002G013082P05AtanH3 q11EdgeS002G013082P05AtanH2 q11EdgeS002G013082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f28effbf080f52db : q11EdgeS002G013082P05AtanH1 = N3.frac (7476826865446009541640923551383503094346787238355789377368049365884950487687520391697876607071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanH1_exact : hsum (-q11EdgeS002G013082P05AtanDown ^ 2) 1 5 = q11EdgeS002G013082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge8 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (-877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P05AtanH1 = N3.frac (7476826865446009541640923551383503094346787238355789377368049365884950487687520391697876607071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f28effbf080f52db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P05AtanH2 = N3.frac (296473035734603354487947494981761871034675617932090366320369605719585133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_93b9c0d68ba7cd78
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-877956792213177705625 : Int) * (296473035734603354487947494981761871034675617932090366320369605719585133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-52058103086251033207251712977558588899439944633511004983125734928842796237772074355960094625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH2) = N3.frac (-52058103086251033207251712977558588899439944633511004983125734928842796237772074355960094625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-52058103086251033207251712977558588899439944633511004983125734928842796237772074355960094625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7476826865446009541640923551383503094346787238355789377368049365884950487687520391697876607071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH2)) = N3.frac (7476826865446009541640923551383503094346787238355789377368049365884950487687520391697876607071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7476826865446009541640923551383503094346787238355789377368049365884950487687520391697876607071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7476826865446009541640923551383503094346787238355789377368049365884950487687520391697876607071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH2)) = q11EdgeS002G013082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P05AtanDown ^ 2) 1 4 q11EdgeS002G013082P05AtanH2 q11EdgeS002G013082P05AtanH1 q11EdgeS002G013082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a4688dd786666e3 : q11EdgeS002G013082P05AtanH0 = N3.frac (1700035062450615593898924327773981495413791466508613334597566010869919770791722873812668805576499454382925319398689593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanH0_exact : hsum (-q11EdgeS002G013082P05AtanDown ^ 2) 0 6 = q11EdgeS002G013082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge8 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (-877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P05AtanH0 = N3.frac (1700035062450615593898924327773981495413791466508613334597566010869919770791722873812668805576499454382925319398689593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1a4688dd786666e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P05AtanH1 = N3.frac (7476826865446009541640923551383503094346787238355789377368049365884950487687520391697876607071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f28effbf080f52db
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-877956792213177705625 : Int) * (7476826865446009541640923551383503094346787238355789377368049365884950487687520391697876607071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-6564330930720286982911596563488777518724740643421324207944447201473053436250060794211601588203454309511755431474375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH1) = N3.frac (-6564330930720286982911596563488777518724740643421324207944447201473053436250060794211601588203454309511755431474375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-6564330930720286982911596563488777518724740643421324207944447201473053436250060794211601588203454309511755431474375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1700035062450615593898924327773981495413791466508613334597566010869919770791722873812668805576499454382925319398689593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH1)) = N3.frac (1700035062450615593898924327773981495413791466508613334597566010869919770791722873812668805576499454382925319398689593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1700035062450615593898924327773981495413791466508613334597566010869919770791722873812668805576499454382925319398689593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1700035062450615593898924327773981495413791466508613334597566010869919770791722873812668805576499454382925319398689593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P05AtanDown ^ 2)) * q11EdgeS002G013082P05AtanH1)) = q11EdgeS002G013082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P05AtanDown ^ 2) 0 5 q11EdgeS002G013082P05AtanH1 q11EdgeS002G013082P05AtanH0 q11EdgeS002G013082P05AtanH1_exact hBridge33
theorem q11EdgeS002G013082P05AtanP0_exact : (q11EdgeS002G013082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G013082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b65333220705f61b : q11EdgeS002G013082P05AtanP1 = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanP1_exact : (q11EdgeS002G013082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G013082P05AtanP1 = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b65333220705f61b
  have hBridge2 : q11EdgeS002G013082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge10 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (877956792213177705625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P05AtanP0 * (q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (877956792213177705625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (877956792213177705625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P05AtanP0 * (q11EdgeS002G013082P05AtanDown ^ 2)) = q11EdgeS002G013082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05AtanDown ^ 2) 0 q11EdgeS002G013082P05AtanP0 q11EdgeS002G013082P05AtanP1 q11EdgeS002G013082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8b620e1a7434526c : q11EdgeS002G013082P05AtanP2 = N3.frac (770808128993252893158335444175539156640625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanP2_exact : (q11EdgeS002G013082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G013082P05AtanP2 = N3.frac (770808128993252893158335444175539156640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8b620e1a7434526c
  have hBridge2 : q11EdgeS002G013082P05AtanP1 = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b65333220705f61b
  have hBridge3 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge10 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (877956792213177705625 : Int) * (877956792213177705625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (770808128993252893158335444175539156640625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P05AtanP1 * (q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (770808128993252893158335444175539156640625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (770808128993252893158335444175539156640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (770808128993252893158335444175539156640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P05AtanP1 * (q11EdgeS002G013082P05AtanDown ^ 2)) = q11EdgeS002G013082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05AtanDown ^ 2) 1 q11EdgeS002G013082P05AtanP1 q11EdgeS002G013082P05AtanP2 q11EdgeS002G013082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b857c35a48eb9b7 : q11EdgeS002G013082P05AtanP3 = N3.frac (676736232342757608137891627497138652668045329034995920166015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanP3_exact : (q11EdgeS002G013082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G013082P05AtanP3 = N3.frac (676736232342757608137891627497138652668045329034995920166015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2b857c35a48eb9b7
  have hBridge2 : q11EdgeS002G013082P05AtanP2 = N3.frac (770808128993252893158335444175539156640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8b620e1a7434526c
  have hBridge3 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge10 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (770808128993252893158335444175539156640625 : Int) * (877956792213177705625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (676736232342757608137891627497138652668045329034995920166015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P05AtanP2 * (q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (676736232342757608137891627497138652668045329034995920166015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (676736232342757608137891627497138652668045329034995920166015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (676736232342757608137891627497138652668045329034995920166015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P05AtanP2 * (q11EdgeS002G013082P05AtanDown ^ 2)) = q11EdgeS002G013082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05AtanDown ^ 2) 2 q11EdgeS002G013082P05AtanP2 q11EdgeS002G013082P05AtanP3 q11EdgeS002G013082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5810eac4ba27b040 : q11EdgeS002G013082P05AtanP4 = N3.frac (594145171722079191398472412409395406450376497218427161799221811139101880035400390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanP4_exact : (q11EdgeS002G013082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G013082P05AtanP4 = N3.frac (594145171722079191398472412409395406450376497218427161799221811139101880035400390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5810eac4ba27b040
  have hBridge2 : q11EdgeS002G013082P05AtanP3 = N3.frac (676736232342757608137891627497138652668045329034995920166015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2b857c35a48eb9b7
  have hBridge3 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge10 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (676736232342757608137891627497138652668045329034995920166015625 : Int) * (877956792213177705625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (594145171722079191398472412409395406450376497218427161799221811139101880035400390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P05AtanP3 * (q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (594145171722079191398472412409395406450376497218427161799221811139101880035400390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (594145171722079191398472412409395406450376497218427161799221811139101880035400390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (594145171722079191398472412409395406450376497218427161799221811139101880035400390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P05AtanP3 * (q11EdgeS002G013082P05AtanDown ^ 2)) = q11EdgeS002G013082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05AtanDown ^ 2) 3 q11EdgeS002G013082P05AtanP3 q11EdgeS002G013082P05AtanP4 q11EdgeS002G013082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_90d870f838e2ecc7 : q11EdgeS002G013082P05AtanP5 = N3.frac (521633789074064266966041305076335365714002347630592821353358226227654504966139779897742524051666259765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanP5_exact : (q11EdgeS002G013082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G013082P05AtanP5 = N3.frac (521633789074064266966041305076335365714002347630592821353358226227654504966139779897742524051666259765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_90d870f838e2ecc7
  have hBridge2 : q11EdgeS002G013082P05AtanP4 = N3.frac (594145171722079191398472412409395406450376497218427161799221811139101880035400390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5810eac4ba27b040
  have hBridge3 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge10 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (594145171722079191398472412409395406450376497218427161799221811139101880035400390625 : Int) * (877956792213177705625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (521633789074064266966041305076335365714002347630592821353358226227654504966139779897742524051666259765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P05AtanP4 * (q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (521633789074064266966041305076335365714002347630592821353358226227654504966139779897742524051666259765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (521633789074064266966041305076335365714002347630592821353358226227654504966139779897742524051666259765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (521633789074064266966041305076335365714002347630592821353358226227654504966139779897742524051666259765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P05AtanP4 * (q11EdgeS002G013082P05AtanDown ^ 2)) = q11EdgeS002G013082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05AtanDown ^ 2) 4 q11EdgeS002G013082P05AtanP4 q11EdgeS002G013082P05AtanP5 q11EdgeS002G013082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_45f814e8a70f2519 : q11EdgeS002G013082P05AtanP6 = N3.frac (457971928165470808558621410769930878003566129352180384897376919440346224920351236076484961050027000072797389090061187744140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanP6_exact : (q11EdgeS002G013082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G013082P05AtanP6 = N3.frac (457971928165470808558621410769930878003566129352180384897376919440346224920351236076484961050027000072797389090061187744140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_45f814e8a70f2519
  have hBridge2 : q11EdgeS002G013082P05AtanP5 = N3.frac (521633789074064266966041305076335365714002347630592821353358226227654504966139779897742524051666259765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_90d870f838e2ecc7
  have hBridge3 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29630335675 : Int) * (29630335675 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (877956792213177705625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P05AtanDown ^ 2) = (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanDown) := pow_two q11EdgeS002G013082P05AtanDown
  have hBridge10 : (q11EdgeS002G013082P05AtanDown ^ 2) = N3.frac (877956792213177705625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (521633789074064266966041305076335365714002347630592821353358226227654504966139779897742524051666259765625 : Int) * (877956792213177705625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (457971928165470808558621410769930878003566129352180384897376919440346224920351236076484961050027000072797389090061187744140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P05AtanP5 * (q11EdgeS002G013082P05AtanDown ^ 2)) = N3.frac (457971928165470808558621410769930878003566129352180384897376919440346224920351236076484961050027000072797389090061187744140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (457971928165470808558621410769930878003566129352180384897376919440346224920351236076484961050027000072797389090061187744140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (457971928165470808558621410769930878003566129352180384897376919440346224920351236076484961050027000072797389090061187744140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P05AtanP5 * (q11EdgeS002G013082P05AtanDown ^ 2)) = q11EdgeS002G013082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P05AtanDown ^ 2) 5 q11EdgeS002G013082P05AtanP5 q11EdgeS002G013082P05AtanP6 q11EdgeS002G013082P05AtanP5_exact hBridge19
def q11EdgeS002G013082P05AtanSeries : QI := ⟨((49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825 : Rat) / (9009 * 2 ^ 494)), ((49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G013082P05AtanShifted : QI := ⟨((49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825 : Rat) / (9009 * 2 ^ 494)), ((49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G013082P05AtanPositive : QI := ⟨((64307622679165255129956403532163431568603680462011971877160269199171468718127700209735553999112222932383310487464515914667754375895302039728335196251705742309942602313 : Rat) / (859165191650390625 * 2 ^ 494)), ((64307622679207015154530844323852188361987343574401910038091276102826794720571837935625690083104231931988666965468238961038720462241240984996971539135668420519019697591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G013082P05AtanValue : QI := ⟨((1609043368625 : Rat) / 1099511627776), ((1609043368627 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5194464ad878d883 : q11EdgeS002G013082P05AtanSeries.lo = N3.frac (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73534b3472622466 : q11EdgeS002G013082P05AtanSeries.hi = N3.frac (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanSeries_exact : atser q11EdgeS002G013082P05AtanRatio = q11EdgeS002G013082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082P05AtanRatio q11EdgeS002G013082P05AtanDown q11EdgeS002G013082P05AtanUp q11EdgeS002G013082P05AtanH0 q11EdgeS002G013082P05AtanP6 q11EdgeS002G013082P05AtanSeries
    q11EdgeS002G013082P05AtanDown_exact q11EdgeS002G013082P05AtanUp_exact q11EdgeS002G013082P05AtanH0_exact q11EdgeS002G013082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P05AtanDown = N3.frac (29630335675) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G013082P05AtanUp = N3.frac (118521342701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P05AtanH0 = N3.frac (1700035062450615593898924327773981495413791466508613334597566010869919770791722873812668805576499454382925319398689593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1a4688dd786666e3
  have hBridge7 : q11EdgeS002G013082P05AtanP6 = N3.frac (457971928165470808558621410769930878003566129352180384897376919440346224920351236076484961050027000072797389090061187744140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_45f814e8a70f2519
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (29630335675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29630335675 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (29630335675 : Int) * (1700035062450615593898924327773981495413791466508613334597566010869919770791722873812668805576499454382925319398689593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (50372609559681328157614609853366797240349114177100733382906971940046421568877809262645043776832990724820427202239761795719130275 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanH0) = N3.frac (50372609559681328157614609853366797240349114177100733382906971940046421568877809262645043776832990724820427202239761795719130275) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29630335675 : Int) * (457971928165470808558621410769930878003566129352180384897376919440346224920351236076484961050027000072797389090061187744140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (13569861961269887002005615316355112111793138259765575097659978550014891782609057263847419370001600479970236075002095799148082733154296875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanP6) = N3.frac (13569861961269887002005615316355112111793138259765575097659978550014891782609057263847419370001600479970236075002095799148082733154296875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13569861961269887002005615316355112111793138259765575097659978550014891782609057263847419370001600479970236075002095799148082733154296875 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (13569861961269887002005615316355112111793138259765575097659978550014891782609057263847419370001600479970236075002095799148082733154296875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanP6) / (13 : Rat)) = N3.frac (13569861961269887002005615316355112111793138259765575097659978550014891782609057263847419370001600479970236075002095799148082733154296875) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((50372609559681328157614609853366797240349114177100733382906971940046421568877809262645043776832990724820427202239761795719130275 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (13569861961269887002005615316355112111793138259765575097659978550014891782609057263847419370001600479970236075002095799148082733154296875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanH0) - ((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanP6) / (13 : Rat))) = N3.frac (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((50372609559681328157614609853366797240349114177100733382906971940046421568877809262645043776832990724820427202239761795719130275 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (13569861961269887002005615316355112111793138259765575097659978550014891782609057263847419370001600479970236075002095799148082733154296875 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (49478607992187585665864147880850310650386212891626565582161482252690205749394436614598982642850775067234690093820224591275456330720500018901584682985575 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanH0) + ((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanP6) / (13 : Rat))) = N3.frac (49478607992187585665864147880850310650386212891626565582161482252690205749394436614598982642850775067234690093820224591275456330720500018901584682985575) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((118521342701 : Int) * 274877906944 - (29630335675 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G013082P05AtanUp - q11EdgeS002G013082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((49478607992187585665864147880850310650386212891626565582161482252690205749394436614598982642850775067234690093820224591275456330720500018901584682985575 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanH0) + ((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P05AtanUp - q11EdgeS002G013082P05AtanDown)) = N3.frac (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082P05AtanSeries.lo = N3.frac (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5194464ad878d883
  have hBridge52 : q11EdgeS002G013082P05AtanSeries.hi = N3.frac (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_73534b3472622466
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanH0) - ((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanP6) / (13 : Rat))) = q11EdgeS002G013082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanH0) + ((q11EdgeS002G013082P05AtanDown * q11EdgeS002G013082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P05AtanUp - q11EdgeS002G013082P05AtanDown)) = q11EdgeS002G013082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ec55b12024653314 : q11EdgeS002G013082P05AtanShifted.lo = N3.frac (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ed3c48084b919f1 : q11EdgeS002G013082P05AtanShifted.hi = N3.frac (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanShifted_exact : atanS q11EdgeS002G013082P05AtanReduced = q11EdgeS002G013082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082P05AtanReduced q11EdgeS002G013082P05AtanRatio q11EdgeS002G013082P05AtanIndex q11EdgeS002G013082P05AtanSeries q11EdgeS002G013082P05AtanShifted
    q11EdgeS002G013082P05AtanIndex_exact q11EdgeS002G013082P05AtanRatio_exact q11EdgeS002G013082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P05AtanSeries.lo = N3.frac (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5194464ad878d883
  have hBridge5 : q11EdgeS002G013082P05AtanSeries.hi = N3.frac (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_73534b3472622466
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082P05AtanSeries.lo) = N3.frac (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082P05AtanSeries.hi) = N3.frac (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082P05AtanShifted.lo = N3.frac (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec55b12024653314
  have hBridge17 : q11EdgeS002G013082P05AtanShifted.hi = N3.frac (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ed3c48084b919f1
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082P05AtanSeries.lo) = q11EdgeS002G013082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082P05AtanSeries.hi) = q11EdgeS002G013082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e3108f7df95918d8 : q11EdgeS002G013082P05AtanPositive.lo = N3.frac (64307622679165255129956403532163431568603680462011971877160269199171468718127700209735553999112222932383310487464515914667754375895302039728335196251705742309942602313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e079c1574ed659ab : q11EdgeS002G013082P05AtanPositive.hi = N3.frac (64307622679207015154530844323852188361987343574401910038091276102826794720571837935625690083104231931988666965468238961038720462241240984996971539135668420519019697591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P05AtanPositive_exact : atanP q11EdgeS002G013082P05AtanMagnitude = q11EdgeS002G013082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082P05AtanMagnitude q11EdgeS002G013082P05AtanReduced q11EdgeS002G013082P05AtanShifted q11EdgeS002G013082P05AtanPositive
    q11EdgeS002G013082P05AtanReduced_exact q11EdgeS002G013082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P05AtanMagnitude = N3.frac (59613649613011347037) (6426025534375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6426025534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6426025534374999999 rfl
  have hInt7 : (1 : Int) * 6426025534375000000 < (59613649613011347037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53187624078636347036 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082P05AtanShifted.lo = N3.frac (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ec55b12024653314
  have hBridge24 : q11EdgeS002G013082P05AtanShifted.hi = N3.frac (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ed3c48084b919f1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (49478607992606663430163611719375677574243046994026050703341133350615066242477212892782253163890496998491029035396986802933110858528705665370204806883431 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64307622679165255129956403532163431568603680462011971877160269199171468718127700209735553999112222932383310487464515914667754375895302039728335196251705742309942602313 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P05AtanShifted.hi) = N3.frac (64307622679165255129956403532163431568603680462011971877160269199171468718127700209735553999112222932383310487464515914667754375895302039728335196251705742309942602313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (49478607992168777837185827817465530867557744706239620292533447165604849019124115974588286489483082543987867875554985844075503425942880776233432827516825 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64307622679207015154530844323852188361987343574401910038091276102826794720571837935625690083104231931988666965468238961038720462241240984996971539135668420519019697591 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P05AtanShifted.lo) = N3.frac (64307622679207015154530844323852188361987343574401910038091276102826794720571837935625690083104231931988666965468238961038720462241240984996971539135668420519019697591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082P05AtanPositive.lo = N3.frac (64307622679165255129956403532163431568603680462011971877160269199171468718127700209735553999112222932383310487464515914667754375895302039728335196251705742309942602313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3108f7df95918d8
  have hBridge46 : q11EdgeS002G013082P05AtanPositive.hi = N3.frac (64307622679207015154530844323852188361987343574401910038091276102826794720571837935625690083104231931988666965468238961038720462241240984996971539135668420519019697591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e079c1574ed659ab
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64307622679165255129956403532163431568603680462011971877160269199171468718127700209735553999112222932383310487464515914667754375895302039728335196251705742309942602313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64307622679165255129956403532163431568603680462011971877160269199171468718127700209735553999112222932383310487464515914667754375895302039728335196251705742309942602313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P05AtanShifted.hi) = q11EdgeS002G013082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64307622679207015154530844323852188361987343574401910038091276102826794720571837935625690083104231931988666965468238961038720462241240984996971539135668420519019697591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64307622679207015154530844323852188361987343574401910038091276102826794720571837935625690083104231931988666965468238961038720462241240984996971539135668420519019697591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P05AtanShifted.lo) = q11EdgeS002G013082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082P05AtanValue_exact : atanI q11EdgeS002G013082P05AtanArgument = q11EdgeS002G013082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082P05AtanArgument q11EdgeS002G013082P05AtanMagnitude q11EdgeS002G013082P05AtanPositive q11EdgeS002G013082P05AtanValue
    q11EdgeS002G013082P05AtanMagnitude_exact q11EdgeS002G013082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P05AtanArgument = N3.frac (59613649613011347037) (6426025534375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6426025534375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6426025534374999999 rfl
  have hInt7 : (0 : Int) * 6426025534375000000 ≤ (59613649613011347037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59613649613011347037 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P05AtanPositive.lo = N3.frac (64307622679165255129956403532163431568603680462011971877160269199171468718127700209735553999112222932383310487464515914667754375895302039728335196251705742309942602313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3108f7df95918d8
  have hBridge10 : q11EdgeS002G013082P05AtanPositive.hi = N3.frac (64307622679207015154530844323852188361987343574401910038091276102826794720571837935625690083104231931988666965468238961038720462241240984996971539135668420519019697591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e079c1574ed659ab
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1609043368625 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64307622679165255129956403532163431568603680462011971877160269199171468718127700209735553999112222932383310487464515914667754375895302039728335196251705742309942602313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4278987968973134853707173950232313764199040124692928640095743958845432300680668747209773786289532913397080406108491111314259079929990981121317743771384978296052645888 rfl
  have hInt13 : (64307622679165255129956403532163431568603680462011971877160269199171468718127700209735553999112222932383310487464515914667754375895302039728335196251705742309942602313 : Int) * 1099511627776 < ((1609043368625 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39664500608834324540850340804778053811565210917914454325670107680631089566549438239764972592615153286882420879005184303787445315217990522510507561828615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G013082P05AtanPositive.lo) = N3.frac (1609043368625) 1099511627776 := root129_rdn_cert (1609043368625 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1609043368627 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64307622679207015154530844323852188361987343574401910038091276102826794720571837935625690083104231931988666965468238961038720462241240984996971539135668420519019697591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6251131986974832013788773046271481777902130051316793943090989718661735935644986012443098739911689451737444824621266840128052244212928441626971041066226466087675887615 rfl
  have hInt17 : (64307622679207015154530844323852188361987343574401910038091276102826794720571837935625690083104231931988666965468238961038720462241240984996971539135668420519019697591 : Int) * 1099511627776 ≤ (1609043368627 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37692356590832627380768741708738885797862120991290589022674861920814785931585120974531647638992996748542056460492408574973652150935053062004854264533773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G013082P05AtanPositive.hi) = N3.frac (1609043368627) 1099511627776 := root129_rup_cert (1609043368627 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082P05AtanValue.lo = N3.frac (1609043368625) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G013082P05AtanValue.hi = N3.frac (1609043368627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1609043368625 : Int) * 1099511627776 = (1609043368625 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082P05AtanPositive.lo) = q11EdgeS002G013082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1609043368627 : Int) * 1099511627776 = (1609043368627 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082P05AtanPositive.hi) = q11EdgeS002G013082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082P05 : EV := ⟨⟨((-349648337581 : Rat) / 549755813888), ((-699296675159 : Rat) / 1099511627776)⟩, ⟨((930958082221 : Rat) / 2199023255552), ((930958082223 : Rat) / 2199023255552)⟩, ⟨((1609043368625 : Rat) / 1099511627776), ((1609043368627 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G013082P05AtU_exact : edge q11EdgeS002G013082P05U q11EdgeS002G013082Y = q11EdgeS002G013082P05 := by
  refine q11Edge082_exact q11EdgeS002G013082P05U q11EdgeS002G013082Y q11EdgeS002G013082P05LogArgument q11EdgeS002G013082P05AtanArgument q11EdgeS002G013082P05LogValue q11EdgeS002G013082P05AtanValue q11EdgeS002G013082P05
    q11EdgeS002G013082P05LogArgument_exact q11EdgeS002G013082P05AtanArgument_exact q11EdgeS002G013082P05LogValue_exact q11EdgeS002G013082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P05U = N3.frac (59613649613011347037) (39264082995502002500) := rfl
  have hBridge5 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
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
  have hInt17 : 0 < (39264082995502002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39264082995502002499 rfl
  have hInt18 : (0 : Int) * 39264082995502002500 ≤ (59613649613011347037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59613649613011347037 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082P05LogValue.lo = N3.frac (930958082221) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082P05LogValue.hi = N3.frac (930958082223) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (930958082221 : Int) * (2199023255552 : Int) = (930958082221 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.lo) = N3.frac (930958082221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (930958082223 : Int) * (2199023255552 : Int) = (930958082223 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.hi) = N3.frac (930958082223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082P05AtanValue.lo = N3.frac (1609043368625) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G013082P05AtanValue.hi = N3.frac (1609043368627) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((930958082221 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1268065173331 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1268065173331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59613649613011347037 : Int) * (-1268065173331 : Int) * (86342631615032737710085242880000 : Int) = (-75593992929416734853343198270247 : Int) * 39264082995502002500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75593992929416734853343198270247) (86342631615032737710085242880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (1609043368625 : Int) * (1079282895187909221376065536 : Int) = (258493844317525393349609375 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082P05AtanValue.lo) = N3.frac (258493844317525393349609375) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75593992929416734853343198270247 : Int) * 1079282895187909221376065536 + (258493844317525393349609375 : Int) * 86342631615032737710085242880000) * (86342631615032737710085242880000 : Int) = (-54914485384014703385374448270247 : Int) * 86342631615032737710085242880000 * 1079282895187909221376065536 := rfl
  have hBridge57 : ((q11EdgeS002G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P05AtanValue.lo)) = N3.frac (-54914485384014703385374448270247) (86342631615032737710085242880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((930958082223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1268065173329 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1268065173329) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39264082995502002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59613649613011347037 : Int) * (-1268065173329 : Int) * (86342631615032737710085242880000 : Int) = (-75593992929297507554117175576173 : Int) * 39264082995502002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.hi) - (1 : Rat))) = N3.frac (-75593992929297507554117175576173) (86342631615032737710085242880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (1609043368627 : Int) * (1079282895187909221376065536 : Int) = (258493844317846694626328125 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082P05AtanValue.hi) = N3.frac (258493844317846694626328125) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86342631615032737710085242880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75593992929297507554117175576173 : Int) * 1079282895187909221376065536 + (258493844317846694626328125 : Int) * 86342631615032737710085242880000) * (86342631615032737710085242880000 : Int) = (-54914485383869771984010925576173 : Int) * 86342631615032737710085242880000 * 1079282895187909221376065536 := rfl
  have hBridge77 : ((q11EdgeS002G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P05AtanValue.hi)) = N3.frac (-54914485383869771984010925576173) (86342631615032737710085242880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86342631615032737710085242880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-699296675162 : Int) * 86342631615032737710085242880000 ≤ (-54914485384014703385374448270247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70412849274150372688046826979328 rfl
  have hInt80 : (-54914485384014703385374448270247 : Int) * 1099511627776 < ((-699296675162 : Int)+1) * 86342631615032737710085242880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15929782340882365022038415900671 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P05AtanValue.lo))) = N3.frac (-699296675162) 1099511627776 := root129_rdn_cert (-699296675162 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86342631615032737710085242880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-699296675159 : Int)-1) * 86342631615032737710085242880000 < (-54914485383869771984010925576173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57081347073148520538696950218751 rfl
  have hInt84 : (-54914485383869771984010925576173 : Int) * 1099511627776 ≤ (-699296675159 : Int) * 86342631615032737710085242880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29261284541884217171388292661248 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P05AtanValue.hi))) = N3.frac (-699296675159) 1099511627776 := root129_rup_cert (-699296675159 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082P05.g.lo = N3.frac (-349648337581) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-699296675162 : Int) * 549755813888 = (-349648337581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P05AtanValue.lo))) = q11EdgeS002G013082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082P05.g.hi = N3.frac (-699296675159) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-699296675159 : Int) * 1099511627776 = (-699296675159 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P05AtanValue.hi))) = q11EdgeS002G013082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082P05.l.lo = N3.frac (930958082221) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (930958082221 : Int) * 2199023255552 = (930958082221 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.lo) = q11EdgeS002G013082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082P05.l.hi = N3.frac (930958082223) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (930958082223 : Int) * 2199023255552 = (930958082223 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P05LogValue.hi) = q11EdgeS002G013082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082P05.a.lo = N3.frac (1609043368625) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1609043368625 : Int) * 1099511627776 = (1609043368625 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G013082P05AtanValue.lo = q11EdgeS002G013082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082P05.a.hi = N3.frac (1609043368627) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1609043368627 : Int) * 1099511627776 = (1609043368627 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G013082P05AtanValue.hi = q11EdgeS002G013082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082P05_exact : edge (q11EdgeS002G013082X - pinnedEdge 5) q11EdgeS002G013082Y = q11EdgeS002G013082P05 := by
  rw [q11EdgeS002G013082P05U_exact]
  exact q11EdgeS002G013082P05AtU_exact

end Li2Lean.P0.Q11Data
end
