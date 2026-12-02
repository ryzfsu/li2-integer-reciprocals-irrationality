/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G031.Coordinates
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
def q11EdgeS002G031082P01U : Rat := ((8110160422498782247 : Rat) / 4029397519994702500)
def q11EdgeS002G031082P01LogArgument : Rat := ((66391356217082503682880040197922369009 : Rat) / 16236044374139458933275628063506250000)
def q11EdgeS002G031082P01AtanArgument : Rat := ((8110160422498782247 : Rat) / 785273289000000000)
theorem q11EdgeS002G031082P01U_exact : q11EdgeS002G031082X - pinnedEdge 1 = q11EdgeS002G031082P01U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 32 - (12 : Int) * 8058795039989405000) * (4029397519994702500 : Int) = (8110160422498782247 : Int) * 8058795039989405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G031082X - pinnedEdge 1) = N3.frac (8110160422498782247) (4029397519994702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082P01U = N3.frac (8110160422498782247) (4029397519994702500) := rfl
  have hInt9 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8110160422498782247 : Int) * 4029397519994702500 = (8110160422498782247 : Int) * 4029397519994702500 := rfl
  have hBridge12 : (q11EdgeS002G031082X - pinnedEdge 1) = q11EdgeS002G031082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082P01LogArgument_exact : q11EdgeS002G031082P01U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082P01LogArgument := by
  have hBridge1 : q11EdgeS002G031082P01U = N3.frac (8110160422498782247) (4029397519994702500) := rfl
  have hInt2 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8110160422498782247 : Int) * (8110160422498782247 : Int) * (16236044374139458933275628063506250000 : Int) = (65774702078665626161880040197922369009 : Int) * 4029397519994702500 * 4029397519994702500 := rfl
  have hBridge6 : (q11EdgeS002G031082P01U * q11EdgeS002G031082P01U) = N3.frac (65774702078665626161880040197922369009) (16236044374139458933275628063506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01U ^ 2) = (q11EdgeS002G031082P01U * q11EdgeS002G031082P01U) := pow_two q11EdgeS002G031082P01U
  have hBridge8 : (q11EdgeS002G031082P01U ^ 2) = N3.frac (65774702078665626161880040197922369009) (16236044374139458933275628063506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt10 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314109315600000 : Int) * (314109315600000 : Int) * (2597767099862313429324100490161 : Int) = (98664662146700403360000000000 : Int) * 1611759007997881 * 1611759007997881 := rfl
  have hBridge14 : (q11EdgeS002G031082Y * q11EdgeS002G031082Y) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G031082Y ^ 2) = (q11EdgeS002G031082Y * q11EdgeS002G031082Y) := pow_two q11EdgeS002G031082Y
  have hBridge16 : (q11EdgeS002G031082Y ^ 2) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := hBridge15.trans hBridge14
  have hInt17 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((65774702078665626161880040197922369009 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 16236044374139458933275628063506250000) * (16236044374139458933275628063506250000 : Int) = (66391356217082503682880040197922369009 : Int) * 16236044374139458933275628063506250000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082P01U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (66391356217082503682880040197922369009) (16236044374139458933275628063506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082P01LogArgument = N3.frac (66391356217082503682880040197922369009) (16236044374139458933275628063506250000) := rfl
  have hInt23 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66391356217082503682880040197922369009 : Int) * 16236044374139458933275628063506250000 = (66391356217082503682880040197922369009 : Int) * 16236044374139458933275628063506250000 := rfl
  have hBridge26 : ((q11EdgeS002G031082P01U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082P01AtanArgument_exact : q11EdgeS002G031082P01U / q11EdgeS002G031082Y = q11EdgeS002G031082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G031082P01U = N3.frac (8110160422498782247) (4029397519994702500) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8110160422498782247 : Int) * 1611759007997881 * (785273289000000000 : Int) = (8110160422498782247 : Int) * 4029397519994702500 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082P01U / q11EdgeS002G031082Y) = N3.frac (8110160422498782247) (785273289000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082P01AtanArgument = N3.frac (8110160422498782247) (785273289000000000) := rfl
  have hInt10 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8110160422498782247 : Int) * 785273289000000000 = (8110160422498782247 : Int) * 785273289000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082P01U / q11EdgeS002G031082Y) = q11EdgeS002G031082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082P01LogK : Int := 2
def q11EdgeS002G031082P01LogDown : Rat := ((562006256437 : Rat) / 549755813888)
def q11EdgeS002G031082P01LogUp : Rat := ((1124012512875 : Rat) / 1099511627776)
def q11EdgeS002G031082P01LogY : Rat := ((12250442549 : Rat) / 1111762070325)
theorem q11EdgeS002G031082P01LogK_exact : logRed q11EdgeS002G031082P01LogArgument = q11EdgeS002G031082P01LogK := by
  have hBridge1 : q11EdgeS002G031082P01LogArgument = N3.frac (66391356217082503682880040197922369009) (16236044374139458933275628063506250000) := rfl
  have hInt2 : (16236044374139458933275628063506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2561373196064060507984343007871060111 : Int) * 66391356217082503682880040197922369009 + (10473797456210098532362384296900514938 : Int) * 16236044374139458933275628063506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082P01LogArgument.num = (66391356217082503682880040197922369009 : Int) ∧ q11EdgeS002G031082P01LogArgument.den = (16236044374139458933275628063506250000 : Nat) := N3.canonical hInt2 (-2561373196064060507984343007871060111) (10473797456210098532362384296900514938) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 66391356217082503682880040197922369009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (66391356217082503682880040197922369009 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 66391356217082503682880040197922369009 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 16236044374139458933275628063506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16236044374139458933275628063506250000 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16236044374139458933275628063506250000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66391356217082503682880040197922369009 : Int) * 1 * (64944177496557835733102512254025000000 : Int) = (66391356217082503682880040197922369009 : Int) * 16236044374139458933275628063506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082P01LogArgument / pow2z (2 : Int)) = N3.frac (66391356217082503682880040197922369009) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (66391356217082503682880040197922369009 : Int) * 3 ≤ (4 : Int) * 64944177496557835733102512254025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60602641334983831883769928422332892973 rfl
  have hBridge42 : (q11EdgeS002G031082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (64944177496557835733102512254025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64944177496557835733102512254024999999 rfl
  have hInt45 : (2 : Int) * 64944177496557835733102512254025000000 ≤ (66391356217082503682880040197922369009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69285713658131839582435096085717107027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (125 : Int) - 123 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G031082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 66391356217082503682880040197922369009 : Int) - (Nat.log2 16236044374139458933275628063506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G031082P01LogDown_exact : rdn (q11EdgeS002G031082P01LogArgument / pow2z q11EdgeS002G031082P01LogK) = q11EdgeS002G031082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G031082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P01LogArgument = N3.frac (66391356217082503682880040197922369009) (16236044374139458933275628063506250000) := rfl
  have hInt10 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66391356217082503682880040197922369009 : Int) * 1 * (64944177496557835733102512254025000000 : Int) = (66391356217082503682880040197922369009 : Int) * 16236044374139458933275628063506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P01LogArgument / pow2z q11EdgeS002G031082P01LogK) = N3.frac (66391356217082503682880040197922369009) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64944177496557835733102512254025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1124012512874 : Int) * 64944177496557835733102512254025000000 ≤ (66391356217082503682880040197922369009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59585814413483118868919091549875993984 rfl
  have hInt18 : (66391356217082503682880040197922369009 : Int) * 1099511627776 < ((1124012512874 : Int)+1) * 64944177496557835733102512254025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5358363083074716864183420704149006015 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082P01LogArgument / pow2z q11EdgeS002G031082P01LogK)) = N3.frac (1124012512874) 1099511627776 := root129_rdn_cert (1124012512874 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P01LogDown = N3.frac (562006256437) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124012512874 : Int) * 549755813888 = (562006256437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082P01LogArgument / pow2z q11EdgeS002G031082P01LogK)) = q11EdgeS002G031082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P01LogUp_exact : rup (q11EdgeS002G031082P01LogArgument / pow2z q11EdgeS002G031082P01LogK) = q11EdgeS002G031082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G031082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P01LogArgument = N3.frac (66391356217082503682880040197922369009) (16236044374139458933275628063506250000) := rfl
  have hInt10 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64944177496557835733102512254025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66391356217082503682880040197922369009 : Int) * 1 * (64944177496557835733102512254025000000 : Int) = (66391356217082503682880040197922369009 : Int) * 16236044374139458933275628063506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P01LogArgument / pow2z q11EdgeS002G031082P01LogK) = N3.frac (66391356217082503682880040197922369009) (64944177496557835733102512254025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64944177496557835733102512254025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1124012512875 : Int)-1) * 64944177496557835733102512254025000000 < (66391356217082503682880040197922369009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59585814413483118868919091549875993983 rfl
  have hInt18 : (66391356217082503682880040197922369009 : Int) * 1099511627776 ≤ (1124012512875 : Int) * 64944177496557835733102512254025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5358363083074716864183420704149006016 rfl
  have hBridge19 : (rup (q11EdgeS002G031082P01LogArgument / pow2z q11EdgeS002G031082P01LogK)) = N3.frac (1124012512875) 1099511627776 := root129_rup_cert (1124012512875 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P01LogUp = N3.frac (1124012512875) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124012512875 : Int) * 1099511627776 = (1124012512875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082P01LogArgument / pow2z q11EdgeS002G031082P01LogK)) = q11EdgeS002G031082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P01LogY_exact : logCoordinate q11EdgeS002G031082P01LogDown = q11EdgeS002G031082P01LogY := by
  have hBridge1 : q11EdgeS002G031082P01LogDown = N3.frac (562006256437) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((562006256437 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (12250442549 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082P01LogDown - (1 : Rat)) = N3.frac (12250442549) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((562006256437 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1111762070325 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082P01LogDown + (1 : Rat)) = N3.frac (1111762070325) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12250442549 : Int) * 549755813888 * (1111762070325 : Int) = (12250442549 : Int) * 549755813888 * (1111762070325 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082P01LogDown - (1 : Rat)) / (q11EdgeS002G031082P01LogDown + (1 : Rat))) = N3.frac (12250442549) (1111762070325) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082P01LogDown = ((q11EdgeS002G031082P01LogDown - (1 : Rat)) / (q11EdgeS002G031082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082P01LogDown = N3.frac (12250442549) (1111762070325) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt23 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12250442549 : Int) * 1111762070325 = (12250442549 : Int) * 1111762070325 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082P01LogDown = q11EdgeS002G031082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082P01LogH0 : Rat := ((222140034788157192273900950271353580541794318164471015352241201719285154731731144132164393925819161168374934763984139907132 : Rat) / 222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125)
def q11EdgeS002G031082P01LogH1 : Rat := ((59909533315428861502273494930835341418344577456130407934178339954259636089311825984244215704852207 : Rat) / 179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125)
def q11EdgeS002G031082P01LogH2 : Rat := ((29082350691867674162227681467847888443860813199684066294856848423077336032 : Rat) / 145399142309860674040534493296365354929306469273597806250732219016845703125)
def q11EdgeS002G031082P01LogH3 : Rat := ((16806648343157330329792466138373358535918236233607 : Rat) / 117635428335578427536205192039880033915973436328125)
def q11EdgeS002G031082P01LogH4 : Rat := ((1510834952358938872024276 : Rat) / 13596163911146632701661875)
def q11EdgeS002G031082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P01LogP1 : Rat := ((150073342646349617401 : Rat) / 1236014901013330245605625)
def q11EdgeS002G031082P01LogP2 : Rat := ((22522008173048658785346676198419081994801 : Rat) / 1527732835526992565405262234284156284623031640625)
def q11EdgeS002G031082P01LogP3 : Rat := ((3379953049637817918286831931353628297527019503339274221132201 : Rat) / 1888300549478710052474473938913835778302681419137633847412106740478515625)
def q11EdgeS002G031082P01LogP4 : Rat := ((507240852146870585051534555635749682642457698305061092662961362611562385391029601 : Rat) / 2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625)
def q11EdgeS002G031082P01LogP5 : Rat := ((76123330208463674255466045100262279452690373572027957667905614728627099984752763019331436383815687001 : Rat) / 2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625)
def q11EdgeS002G031082P01LogP6 : Rat := ((11424082617755985636647632582746257137504310262181279963053153897215710263307832707190200574902110333757067623598319104401 : Rat) / 3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625)
theorem q11EdgeS002G031082P01LogH6_exact : hsum (q11EdgeS002G031082P01LogY ^ 2) 6 0 = q11EdgeS002G031082P01LogH6 := by
  have hBridge1 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt2 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge6 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge8 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082P01LogH5_exact : hsum (q11EdgeS002G031082P01LogY ^ 2) 5 1 = q11EdgeS002G031082P01LogH5 := by
  have hBridge1 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt2 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge6 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge8 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150073342646349617401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1236014901013330245605625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH6)) = q11EdgeS002G031082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 5 0 q11EdgeS002G031082P01LogH6 q11EdgeS002G031082P01LogH5 q11EdgeS002G031082P01LogH6_exact hBridge32
theorem q11EdgeS002G031082P01LogH4_exact : hsum (q11EdgeS002G031082P01LogY ^ 2) 4 2 = q11EdgeS002G031082P01LogH4 := by
  have hBridge1 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt2 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge6 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge8 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P01LogH4 = N3.frac (1510834952358938872024276) (13596163911146632701661875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13596163911146632701661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150073342646349617401 : Int) * (1 : Int) * (13596163911146632701661875 : Int) = (150073342646349617401 : Int) * 1236014901013330245605625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH5) = N3.frac (150073342646349617401) (13596163911146632701661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13596163911146632701661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13596163911146632701661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13596163911146632701661875 + (150073342646349617401 : Int) * 9) * (13596163911146632701661875 : Int) = (1510834952358938872024276 : Int) * 9 * 13596163911146632701661875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH5)) = N3.frac (1510834952358938872024276) (13596163911146632701661875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13596163911146632701661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13596163911146632701661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1510834952358938872024276 : Int) * 13596163911146632701661875 = (1510834952358938872024276 : Int) * 13596163911146632701661875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH5)) = q11EdgeS002G031082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 4 1 q11EdgeS002G031082P01LogH5 q11EdgeS002G031082P01LogH4 q11EdgeS002G031082P01LogH5_exact hBridge32
theorem q11EdgeS002G031082P01LogH3_exact : hsum (q11EdgeS002G031082P01LogY ^ 2) 3 3 = q11EdgeS002G031082P01LogH3 := by
  have hBridge1 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt2 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge6 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge8 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P01LogH3 = N3.frac (16806648343157330329792466138373358535918236233607) (117635428335578427536205192039880033915973436328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P01LogH4 = N3.frac (1510834952358938872024276) (13596163911146632701661875) := rfl
  have hInt19 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13596163911146632701661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16805061190796918219457884577125719130853348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150073342646349617401 : Int) * (1510834952358938872024276 : Int) * (16805061190796918219457884577125719130853348046875 : Int) = (226736051487444333511651606805629294984026676 : Int) * 1236014901013330245605625 * 13596163911146632701661875 := rfl
  have hBridge23 : ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH4) = N3.frac (226736051487444333511651606805629294984026676) (16805061190796918219457884577125719130853348046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16805061190796918219457884577125719130853348046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (117635428335578427536205192039880033915973436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16805061190796918219457884577125719130853348046875 + (226736051487444333511651606805629294984026676 : Int) * 7) * (117635428335578427536205192039880033915973436328125 : Int) = (16806648343157330329792466138373358535918236233607 : Int) * 7 * 16805061190796918219457884577125719130853348046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH4)) = N3.frac (16806648343157330329792466138373358535918236233607) (117635428335578427536205192039880033915973436328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (117635428335578427536205192039880033915973436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (117635428335578427536205192039880033915973436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16806648343157330329792466138373358535918236233607 : Int) * 117635428335578427536205192039880033915973436328125 = (16806648343157330329792466138373358535918236233607 : Int) * 117635428335578427536205192039880033915973436328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH4)) = q11EdgeS002G031082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 3 2 q11EdgeS002G031082P01LogH4 q11EdgeS002G031082P01LogH3 q11EdgeS002G031082P01LogH4_exact hBridge32
theorem q11EdgeS002G031082P01LogH2_exact : hsum (q11EdgeS002G031082P01LogY ^ 2) 2 4 = q11EdgeS002G031082P01LogH2 := by
  have hBridge1 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt2 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge6 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge8 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P01LogH2 = N3.frac (29082350691867674162227681467847888443860813199684066294856848423077336032) (145399142309860674040534493296365354929306469273597806250732219016845703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P01LogH3 = N3.frac (16806648343157330329792466138373358535918236233607) (117635428335578427536205192039880033915973436328125) := rfl
  have hInt19 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117635428335578427536205192039880033915973436328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145399142309860674040534493296365354929306469273597806250732219016845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150073342646349617401 : Int) * (16806648343157330329792466138373358535918236233607 : Int) * (145399142309860674040534493296365354929306469273597806250732219016845703125 : Int) = (2522229895539354120782808574817457999519344964505044710404619708195407 : Int) * 1236014901013330245605625 * 117635428335578427536205192039880033915973436328125 := rfl
  have hBridge23 : ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH3) = N3.frac (2522229895539354120782808574817457999519344964505044710404619708195407) (145399142309860674040534493296365354929306469273597806250732219016845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145399142309860674040534493296365354929306469273597806250732219016845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145399142309860674040534493296365354929306469273597806250732219016845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 145399142309860674040534493296365354929306469273597806250732219016845703125 + (2522229895539354120782808574817457999519344964505044710404619708195407 : Int) * 5) * (145399142309860674040534493296365354929306469273597806250732219016845703125 : Int) = (29082350691867674162227681467847888443860813199684066294856848423077336032 : Int) * 5 * 145399142309860674040534493296365354929306469273597806250732219016845703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH3)) = N3.frac (29082350691867674162227681467847888443860813199684066294856848423077336032) (145399142309860674040534493296365354929306469273597806250732219016845703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145399142309860674040534493296365354929306469273597806250732219016845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145399142309860674040534493296365354929306469273597806250732219016845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29082350691867674162227681467847888443860813199684066294856848423077336032 : Int) * 145399142309860674040534493296365354929306469273597806250732219016845703125 = (29082350691867674162227681467847888443860813199684066294856848423077336032 : Int) * 145399142309860674040534493296365354929306469273597806250732219016845703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH3)) = q11EdgeS002G031082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 2 3 q11EdgeS002G031082P01LogH3 q11EdgeS002G031082P01LogH2 q11EdgeS002G031082P01LogH3_exact hBridge32
theorem q11EdgeS002G031082P01LogH1_exact : hsum (q11EdgeS002G031082P01LogY ^ 2) 1 5 = q11EdgeS002G031082P01LogH1 := by
  have hBridge1 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt2 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge6 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge8 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P01LogH1 = N3.frac (59909533315428861502273494930835341418344577456130407934178339954259636089311825984244215704852207) (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P01LogH2 = N3.frac (29082350691867674162227681467847888443860813199684066294856848423077336032) (145399142309860674040534493296365354929306469273597806250732219016845703125) := rfl
  have hInt19 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145399142309860674040534493296365354929306469273597806250732219016845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150073342646349617401 : Int) * (29082350691867674162227681467847888443860813199684066294856848423077336032 : Int) * (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 : Int) = (4364485580341960326102937159666993289008152398269467051931251518195289375099945267317511492832 : Int) * 1236014901013330245605625 * 145399142309860674040534493296365354929306469273597806250732219016845703125 := rfl
  have hBridge23 : ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH2) = N3.frac (4364485580341960326102937159666993289008152398269467051931251518195289375099945267317511492832) (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 + (4364485580341960326102937159666993289008152398269467051931251518195289375099945267317511492832 : Int) * 3) * (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 : Int) = (59909533315428861502273494930835341418344577456130407934178339954259636089311825984244215704852207 : Int) * 3 * 179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH2)) = N3.frac (59909533315428861502273494930835341418344577456130407934178339954259636089311825984244215704852207) (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59909533315428861502273494930835341418344577456130407934178339954259636089311825984244215704852207 : Int) * 179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 = (59909533315428861502273494930835341418344577456130407934178339954259636089311825984244215704852207 : Int) * 179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH2)) = q11EdgeS002G031082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 1 4 q11EdgeS002G031082P01LogH2 q11EdgeS002G031082P01LogH1 q11EdgeS002G031082P01LogH2_exact hBridge32
theorem q11EdgeS002G031082P01LogH0_exact : hsum (q11EdgeS002G031082P01LogY ^ 2) 0 6 = q11EdgeS002G031082P01LogH0 := by
  have hBridge1 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt2 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge6 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge8 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P01LogH0 = N3.frac (222140034788157192273900950271353580541794318164471015352241201719285154731731144132164393925819161168374934763984139907132) (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P01LogH1 = N3.frac (59909533315428861502273494930835341418344577456130407934178339954259636089311825984244215704852207) (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125) := rfl
  have hInt19 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150073342646349617401 : Int) * (59909533315428861502273494930835341418344577456130407934178339954259636089311825984244215704852207 : Int) * (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 : Int) = (8990823921029253346001231664518010078570526729495575028058358531166095544363863832122159385296995395544333533700454007 : Int) * 1236014901013330245605625 * 179715506489545558625842175981027023275166707911196415401379226108224322399810178116930694580078125 := rfl
  have hBridge23 : ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH1) = N3.frac (8990823921029253346001231664518010078570526729495575028058358531166095544363863832122159385296995395544333533700454007) (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 + (8990823921029253346001231664518010078570526729495575028058358531166095544363863832122159385296995395544333533700454007 : Int) * 1) * (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 : Int) = (222140034788157192273900950271353580541794318164471015352241201719285154731731144132164393925819161168374934763984139907132 : Int) * 1 * 222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH1)) = N3.frac (222140034788157192273900950271353580541794318164471015352241201719285154731731144132164393925819161168374934763984139907132) (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (222140034788157192273900950271353580541794318164471015352241201719285154731731144132164393925819161168374934763984139907132 : Int) * 222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 = (222140034788157192273900950271353580541794318164471015352241201719285154731731144132164393925819161168374934763984139907132 : Int) * 222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P01LogY ^ 2) * q11EdgeS002G031082P01LogH1)) = q11EdgeS002G031082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 0 5 q11EdgeS002G031082P01LogH1 q11EdgeS002G031082P01LogH0 q11EdgeS002G031082P01LogH1_exact hBridge32
theorem q11EdgeS002G031082P01LogP0_exact : (q11EdgeS002G031082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P01LogP0 := by
  have hBridge1 : q11EdgeS002G031082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082P01LogP1_exact : (q11EdgeS002G031082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P01LogP1 := by
  have hBridge1 : q11EdgeS002G031082P01LogP1 = N3.frac (150073342646349617401) (1236014901013330245605625) := rfl
  have hBridge2 : q11EdgeS002G031082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt4 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge8 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge10 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (150073342646349617401 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1 * 1236014901013330245605625 := rfl
  have hBridge15 : (q11EdgeS002G031082P01LogP0 * (q11EdgeS002G031082P01LogY ^ 2)) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150073342646349617401 : Int) * 1236014901013330245605625 = (150073342646349617401 : Int) * 1236014901013330245605625 := rfl
  have hBridge19 : (q11EdgeS002G031082P01LogP0 * (q11EdgeS002G031082P01LogY ^ 2)) = q11EdgeS002G031082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 0 q11EdgeS002G031082P01LogP0 q11EdgeS002G031082P01LogP1 q11EdgeS002G031082P01LogP0_exact hBridge19
theorem q11EdgeS002G031082P01LogP2_exact : (q11EdgeS002G031082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P01LogP2 := by
  have hBridge1 : q11EdgeS002G031082P01LogP2 = N3.frac (22522008173048658785346676198419081994801) (1527732835526992565405262234284156284623031640625) := rfl
  have hBridge2 : q11EdgeS002G031082P01LogP1 = N3.frac (150073342646349617401) (1236014901013330245605625) := rfl
  have hBridge3 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt4 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge8 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge10 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge9.trans hBridge8
  have hInt11 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1527732835526992565405262234284156284623031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150073342646349617401 : Int) * (150073342646349617401 : Int) * (1527732835526992565405262234284156284623031640625 : Int) = (22522008173048658785346676198419081994801 : Int) * 1236014901013330245605625 * 1236014901013330245605625 := rfl
  have hBridge15 : (q11EdgeS002G031082P01LogP1 * (q11EdgeS002G031082P01LogY ^ 2)) = N3.frac (22522008173048658785346676198419081994801) (1527732835526992565405262234284156284623031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1527732835526992565405262234284156284623031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1527732835526992565405262234284156284623031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22522008173048658785346676198419081994801 : Int) * 1527732835526992565405262234284156284623031640625 = (22522008173048658785346676198419081994801 : Int) * 1527732835526992565405262234284156284623031640625 := rfl
  have hBridge19 : (q11EdgeS002G031082P01LogP1 * (q11EdgeS002G031082P01LogY ^ 2)) = q11EdgeS002G031082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 1 q11EdgeS002G031082P01LogP1 q11EdgeS002G031082P01LogP2 q11EdgeS002G031082P01LogP1_exact hBridge19
theorem q11EdgeS002G031082P01LogP3_exact : (q11EdgeS002G031082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P01LogP3 := by
  have hBridge1 : q11EdgeS002G031082P01LogP3 = N3.frac (3379953049637817918286831931353628297527019503339274221132201) (1888300549478710052474473938913835778302681419137633847412106740478515625) := rfl
  have hBridge2 : q11EdgeS002G031082P01LogP2 = N3.frac (22522008173048658785346676198419081994801) (1527732835526992565405262234284156284623031640625) := rfl
  have hBridge3 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt4 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge8 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge10 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge9.trans hBridge8
  have hInt11 : (1527732835526992565405262234284156284623031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1888300549478710052474473938913835778302681419137633847412106740478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22522008173048658785346676198419081994801 : Int) * (150073342646349617401 : Int) * (1888300549478710052474473938913835778302681419137633847412106740478515625 : Int) = (3379953049637817918286831931353628297527019503339274221132201 : Int) * 1527732835526992565405262234284156284623031640625 * 1236014901013330245605625 := rfl
  have hBridge15 : (q11EdgeS002G031082P01LogP2 * (q11EdgeS002G031082P01LogY ^ 2)) = N3.frac (3379953049637817918286831931353628297527019503339274221132201) (1888300549478710052474473938913835778302681419137633847412106740478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1888300549478710052474473938913835778302681419137633847412106740478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1888300549478710052474473938913835778302681419137633847412106740478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3379953049637817918286831931353628297527019503339274221132201 : Int) * 1888300549478710052474473938913835778302681419137633847412106740478515625 = (3379953049637817918286831931353628297527019503339274221132201 : Int) * 1888300549478710052474473938913835778302681419137633847412106740478515625 := rfl
  have hBridge19 : (q11EdgeS002G031082P01LogP2 * (q11EdgeS002G031082P01LogY ^ 2)) = q11EdgeS002G031082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 2 q11EdgeS002G031082P01LogP2 q11EdgeS002G031082P01LogP3 q11EdgeS002G031082P01LogP2_exact hBridge19
theorem q11EdgeS002G031082P01LogP4_exact : (q11EdgeS002G031082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P01LogP4 := by
  have hBridge1 : q11EdgeS002G031082P01LogP4 = N3.frac (507240852146870585051534555635749682642457698305061092662961362611562385391029601) (2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625) := rfl
  have hBridge2 : q11EdgeS002G031082P01LogP3 = N3.frac (3379953049637817918286831931353628297527019503339274221132201) (1888300549478710052474473938913835778302681419137633847412106740478515625) := rfl
  have hBridge3 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt4 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge8 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge10 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge9.trans hBridge8
  have hInt11 : (1888300549478710052474473938913835778302681419137633847412106740478515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3379953049637817918286831931353628297527019503339274221132201 : Int) * (150073342646349617401 : Int) * (2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625 : Int) = (507240852146870585051534555635749682642457698305061092662961362611562385391029601 : Int) * 1888300549478710052474473938913835778302681419137633847412106740478515625 * 1236014901013330245605625 := rfl
  have hBridge15 : (q11EdgeS002G031082P01LogP3 * (q11EdgeS002G031082P01LogY ^ 2)) = N3.frac (507240852146870585051534555635749682642457698305061092662961362611562385391029601) (2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (507240852146870585051534555635749682642457698305061092662961362611562385391029601 : Int) * 2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625 = (507240852146870585051534555635749682642457698305061092662961362611562385391029601 : Int) * 2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625 := rfl
  have hBridge19 : (q11EdgeS002G031082P01LogP3 * (q11EdgeS002G031082P01LogY ^ 2)) = q11EdgeS002G031082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 3 q11EdgeS002G031082P01LogP3 q11EdgeS002G031082P01LogP4 q11EdgeS002G031082P01LogP3_exact hBridge19
theorem q11EdgeS002G031082P01LogP5_exact : (q11EdgeS002G031082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P01LogP5 := by
  have hBridge1 : q11EdgeS002G031082P01LogP5 = N3.frac (76123330208463674255466045100262279452690373572027957667905614728627099984752763019331436383815687001) (2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625) := rfl
  have hBridge2 : q11EdgeS002G031082P01LogP4 = N3.frac (507240852146870585051534555635749682642457698305061092662961362611562385391029601) (2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625) := rfl
  have hBridge3 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt4 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge8 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge10 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge9.trans hBridge8
  have hInt11 : (2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507240852146870585051534555635749682642457698305061092662961362611562385391029601 : Int) * (150073342646349617401 : Int) * (2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625 : Int) = (76123330208463674255466045100262279452690373572027957667905614728627099984752763019331436383815687001 : Int) * 2333967616747344917218729558195156146430736466379174225991938001405510680517015300219879150390625 * 1236014901013330245605625 := rfl
  have hBridge15 : (q11EdgeS002G031082P01LogP4 * (q11EdgeS002G031082P01LogY ^ 2)) = N3.frac (76123330208463674255466045100262279452690373572027957667905614728627099984752763019331436383815687001) (2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76123330208463674255466045100262279452690373572027957667905614728627099984752763019331436383815687001 : Int) * 2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625 = (76123330208463674255466045100262279452690373572027957667905614728627099984752763019331436383815687001 : Int) * 2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625 := rfl
  have hBridge19 : (q11EdgeS002G031082P01LogP4 * (q11EdgeS002G031082P01LogY ^ 2)) = q11EdgeS002G031082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 4 q11EdgeS002G031082P01LogP4 q11EdgeS002G031082P01LogP5 q11EdgeS002G031082P01LogP4_exact hBridge19
theorem q11EdgeS002G031082P01LogP6_exact : (q11EdgeS002G031082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P01LogP6 := by
  have hBridge1 : q11EdgeS002G031082P01LogP6 = N3.frac (11424082617755985636647632582746257137504310262181279963053153897215710263307832707190200574902110333757067623598319104401) (3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625) := rfl
  have hBridge2 : q11EdgeS002G031082P01LogP5 = N3.frac (76123330208463674255466045100262279452690373572027957667905614728627099984752763019331436383815687001) (2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625) := rfl
  have hBridge3 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hInt4 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge8 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge10 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge9.trans hBridge8
  have hInt11 : (2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76123330208463674255466045100262279452690373572027957667905614728627099984752763019331436383815687001 : Int) * (150073342646349617401 : Int) * (3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625 : Int) = (11424082617755985636647632582746257137504310262181279963053153897215710263307832707190200574902110333757067623598319104401 : Int) * 2884818752782287831435778558957000812100204514775863893210560303386415436833594548939380152810829404843888187408447265625 * 1236014901013330245605625 := rfl
  have hBridge15 : (q11EdgeS002G031082P01LogP5 * (q11EdgeS002G031082P01LogY ^ 2)) = N3.frac (11424082617755985636647632582746257137504310262181279963053153897215710263307832707190200574902110333757067623598319104401) (3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11424082617755985636647632582746257137504310262181279963053153897215710263307832707190200574902110333757067623598319104401 : Int) * 3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625 = (11424082617755985636647632582746257137504310262181279963053153897215710263307832707190200574902110333757067623598319104401 : Int) * 3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625 := rfl
  have hBridge19 : (q11EdgeS002G031082P01LogP5 * (q11EdgeS002G031082P01LogY ^ 2)) = q11EdgeS002G031082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01LogY ^ 2) 5 q11EdgeS002G031082P01LogP5 q11EdgeS002G031082P01LogP6 q11EdgeS002G031082P01LogP5_exact hBridge19
def q11EdgeS002G031082P01LogPositive : QI := ⟨((774239330787 : Rat) / 549755813888), ((193559832697 : Rat) / 137438953472)⟩
theorem q11EdgeS002G031082P01LogPositive_exact : logPos q11EdgeS002G031082P01LogArgument q11EdgeS002G031082P01LogK = q11EdgeS002G031082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082P01LogArgument q11EdgeS002G031082P01LogK q11EdgeS002G031082P01LogDown q11EdgeS002G031082P01LogUp q11EdgeS002G031082P01LogY q11EdgeS002G031082P01LogH0 q11EdgeS002G031082P01LogP6 q11EdgeS002G031082P01LogPositive
    q11EdgeS002G031082P01LogDown_exact q11EdgeS002G031082P01LogUp_exact q11EdgeS002G031082P01LogY_exact q11EdgeS002G031082P01LogH0_exact q11EdgeS002G031082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P01LogDown = N3.frac (562006256437) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082P01LogUp = N3.frac (1124012512875) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P01LogY = N3.frac (12250442549) (1111762070325) := rfl
  have hBridge7 : q11EdgeS002G031082P01LogH0 = N3.frac (222140034788157192273900950271353580541794318164471015352241201719285154731731144132164393925819161168374934763984139907132) (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125) := rfl
  have hBridge8 : q11EdgeS002G031082P01LogP6 = N3.frac (11424082617755985636647632582746257137504310262181279963053153897215710263307832707190200574902110333757067623598319104401) (3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (562006256437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 562006256436 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1111762070325 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111762070324 rfl
  have hInt15 : (0 : Int) * 1111762070325 ≤ (12250442549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12250442549 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G031082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12250442549 : Int) * (222140034788157192273900950271353580541794318164471015352241201719285154731731144132164393925819161168374934763984139907132 : Int) * (246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625 : Int) = (2721313734005181069532570263415722998892695588048479306548327840052822813389647888505118370811652201656548854017810580279498761359468 : Int) * 1111762070325 * 222131043964236163020554949039689062531715747637741519777213143360753988636186780268332271766433864172979390430450439453125 := rfl
  have hBridge21 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0) = N3.frac (2721313734005181069532570263415722998892695588048479306548327840052822813389647888505118370811652201656548854017810580279498761359468) (246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2721313734005181069532570263415722998892695588048479306548327840052822813389647888505118370811652201656548854017810580279498761359468 : Int) * (246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625 : Int) = (5442627468010362139065140526831445997785391176096958613096655680105645626779295777010236741623304403313097708035621160558997522718936 : Int) * 1 * 246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0)) = N3.frac (5442627468010362139065140526831445997785391176096958613096655680105645626779295777010236741623304403313097708035621160558997522718936) (246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3964186628422362086454400503449380105675843729542409813806457898761842508322096933892497444248194180955756576259982132382088091942010195036232471466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12250442549 : Int) * (11424082617755985636647632582746257137504310262181279963053153897215710263307832707190200574902110333757067623598319104401 : Int) * (3964186628422362086454400503449380105675843729542409813806457898761842508322096933892497444248194180955756576259982132382088091942010195036232471466064453125 : Int) = (139950067783849229342621011911793511707777746106722897610667504451096509640882267281136691358625073942550172245599164841433583558149 : Int) * 1111762070325 * 3565678965161598311027899209014490719894891040469270754716380010588973416659807951064619303078214304842525278080553168184545378744602203369140625 := rfl
  have hBridge31 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) = N3.frac (139950067783849229342621011911793511707777746106722897610667504451096509640882267281136691358625073942550172245599164841433583558149) (3964186628422362086454400503449380105675843729542409813806457898761842508322096933892497444248194180955756576259982132382088091942010195036232471466064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1111762070325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12250442549 : Int) * (12250442549 : Int) * (1236014901013330245605625 : Int) = (150073342646349617401 : Int) * 1111762070325 * 1111762070325 := rfl
  have hBridge36 : (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) = N3.frac (150073342646349617401) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G031082P01LogY ^ 2) = (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogY) := pow_two q11EdgeS002G031082P01LogY
  have hBridge38 : (q11EdgeS002G031082P01LogY ^ 2) = N3.frac (150073342646349617401) (1236014901013330245605625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1236014901013330245605625 - (150073342646349617401 : Int) * 1) * (1236014901013330245605625 : Int) = (1235864827670683895988224 : Int) * 1 * 1236014901013330245605625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2)) = N3.frac (1235864827670683895988224) (1236014901013330245605625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3964186628422362086454400503449380105675843729542409813806457898761842508322096933892497444248194180955756576259982132382088091942010195036232471466064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1236014901013330245605625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3963705308385108837788166370142889087973705053376705636797117053159776125049615234108239366370585406611557735254505433552616195720478720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1235864827670683895988224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (139950067783849229342621011911793511707777746106722897610667504451096509640882267281136691358625073942550172245599164841433583558149 : Int) * 1236014901013330245605625 * (3963705308385108837788166370142889087973705053376705636797117053159776125049615234108239366370585406611557735254505433552616195720478720000000000000000000000 : Int) = (139950067783849229342621011911793511707777746106722897610667504451096509640882267281136691358625073942550172245599164841433583558149 : Int) * 3964186628422362086454400503449380105675843729542409813806457898761842508322096933892497444248194180955756576259982132382088091942010195036232471466064453125 * (1235864827670683895988224 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2))) = N3.frac (139950067783849229342621011911793511707777746106722897610667504451096509640882267281136691358625073942550172245599164841433583558149) (3963705308385108837788166370142889087973705053376705636797117053159776125049615234108239366370585406611557735254505433552616195720478720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3963705308385108837788166370142889087973705053376705636797117053159776125049615234108239366370585406611557735254505433552616195720478720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1981852654192554418894083185071444543986852526688352818398558526579888062524807617054119683185292703305778867627252716776308097860239360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (139950067783849229342621011911793511707777746106722897610667504451096509640882267281136691358625073942550172245599164841433583558149 : Int) * (1981852654192554418894083185071444543986852526688352818398558526579888062524807617054119683185292703305778867627252716776308097860239360000000000000000000000 : Int) = (139950067783849229342621011911793511707777746106722897610667504451096509640882267281136691358625073942550172245599164841433583558149 : Int) * 1 * 3963705308385108837788166370142889087973705053376705636797117053159776125049615234108239366370585406611557735254505433552616195720478720000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2)))) = N3.frac (139950067783849229342621011911793511707777746106722897610667504451096509640882267281136691358625073942550172245599164841433583558149) (1981852654192554418894083185071444543986852526688352818398558526579888062524807617054119683185292703305778867627252716776308097860239360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G031082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G031082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G031082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G031082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1124012512875 : Int) * 549755813888 - (562006256437 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G031082P01LogUp - q11EdgeS002G031082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1124012512874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (562006256437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1124012512874 : Int) = (1 : Int) * 1099511627776 * (562006256437 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G031082P01LogUp - q11EdgeS002G031082P01LogDown) / q11EdgeS002G031082P01LogDown) = N3.frac (1) (1124012512874) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1981852654192554418894083185071444543986852526688352818398558526579888062524807617054119683185292703305778867627252716776308097860239360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5442627468010362139065140526831445997785391176096958613096655680105645626779295777010236741623304403313097708035621160558997522718936 : Int) * 1981852654192554418894083185071444543986852526688352818398558526579888062524807617054119683185292703305778867627252716776308097860239360000000000000000000000 - (139950067783849229342621011911793511707777746106722897610667504451096509640882267281136691358625073942550172245599164841433583558149 : Int) * 246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625) * (50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000 : Int) = (1121058642971392805643463492224767895867456954600484382199810803082022418402104463852612880002243987063984840743949645528497235352643851432904695642541642453 : Int) * 246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625 * 1981852654192554418894083185071444543986852526688352818398558526579888062524807617054119683185292703305778867627252716776308097860239360000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2))))) = N3.frac (1121058642971392805643463492224767895867456954600484382199810803082022418402104463852612880002243987063984840743949645528497235352643851432904695642541642453) (50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G031082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1121058642971392805643463492224767895867456954600484382199810803082022418402104463852612880002243987063984840743949645528497235352643851432904695642541642453 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000) * (50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000 : Int) = (71638458392630479138661350152109428005121093675634580836262651773340554170563151277340011349812433389808741288456048559227836441296879943300572557229153702613 : Int) * 50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2))))) + ((q11EdgeS002G031082P01LogK : Rat) * L2.lo)) = N3.frac (71638458392630479138661350152109428005121093675634580836262651773340554170563151277340011349812433389808741288456048559227836441296879943300572557229153702613) (50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1981852654192554418894083185071444543986852526688352818398558526579888062524807617054119683185292703305778867627252716776308097860239360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5442627468010362139065140526831445997785391176096958613096655680105645626779295777010236741623304403313097708035621160558997522718936 : Int) * 1981852654192554418894083185071444543986852526688352818398558526579888062524807617054119683185292703305778867627252716776308097860239360000000000000000000000 + (139950067783849229342621011911793511707777746106722897610667504451096509640882267281136691358625073942550172245599164841433583558149 : Int) * 246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625) * (30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000 : Int) = (672635185782835683386082405796948480076737925487457512560047081403793538106509086870704821773843331412223163456463632969375771756891475314019933539898576461 : Int) * 246956869321132791856966375674789582754518685568140740134726417021552882759168538044516945494061057675141411028514073488712310791015625 * 1981852654192554418894083185071444543986852526688352818398558526579888062524807617054119683185292703305778867627252716776308097860239360000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2))))) = N3.frac (672635185782835683386082405796948480076737925487457512560047081403793538106509086870704821773843331412223163456463632969375771756891475314019933539898576461) (30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1124012512874 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((672635185782835683386082405796948480076737925487457512560047081403793538106509086870704821773843331412223163456463632969375771756891475314019933539898576461 : Int) * 1124012512874 + (1 : Int) * 30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000) * (30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000 : Int) = (672635185809988878323856769002038929825086627941528382338890515858932983738888667250484690319208632481402217662976328074470470486101331314019933539898576461 : Int) * 30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000 * 1124012512874 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2))))) + ((q11EdgeS002G031082P01LogUp - q11EdgeS002G031082P01LogDown) / q11EdgeS002G031082P01LogDown)) = N3.frac (672635185809988878323856769002038929825086627941528382338890515858932983738888667250484690319208632481402217662976328074470470486101331314019933539898576461) (30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G031082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6104106174913067610193776210020049195479505782200126680667560261866055232576407460526688624210701526181798912291938367671028941409537228800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((672635185809988878323856769002038929825086627941528382338890515858932983738888667250484690319208632481402217662976328074470470486101331314019933539898576461 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000) * (6104106174913067610193776210020049195479505782200126680667560261866055232576407460526688624210701526181798912291938367671028941409537228800000000000000000000 : Int) = (8596615007121088135639125965336393134295841284532437349346278031167210660368438471592316864906217269746704594506468538311178396635112474022266187981192236969 : Int) * 30520530874565338050968881050100245977397528911000633403337801309330276162882037302633443121053507630908994561459691838355144707047686144000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2))))) + ((q11EdgeS002G031082P01LogUp - q11EdgeS002G031082P01LogDown) / q11EdgeS002G031082P01LogDown)) + ((q11EdgeS002G031082P01LogK : Rat) * L2.hi)) = N3.frac (8596615007121088135639125965336393134295841284532437349346278031167210660368438471592316864906217269746704594506468538311178396635112474022266187981192236969) (6104106174913067610193776210020049195479505782200126680667560261866055232576407460526688624210701526181798912291938367671028941409537228800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1548478661574 : Int) * 50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000 ≤ (71638458392630479138661350152109428005121093675634580836262651773340554170563151277340011349812433389808741288456048559227836441296879943300572557229153702613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19589399925106982057674836639135798221639295923345120127107732244173435505290853279595660132256844172055006511721268477204592837217400671821703802917054578688 rfl
  have hInt114 : (71638458392630479138661350152109428005121093675634580836262651773340554170563151277340011349812433389808741288456048559227836441296879943300572557229153702613 : Int) * 1099511627776 < ((1548478661574 : Int)+1) * 50867551457608896751614801750167076628995881518334389005563002182217126938136728837722405201755846051514990935766153063925241178412810240000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31278151532501914693939965111031278407356585594989268878455269938043691432845875558126745069499001879459984424044884586720648341195409568178296197082945421311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2))))) + ((q11EdgeS002G031082P01LogK : Rat) * L2.lo))) = N3.frac (1548478661574) 1099511627776 := root129_rdn_cert (1548478661574 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6104106174913067610193776210020049195479505782200126680667560261866055232576407460526688624210701526181798912291938367671028941409537228800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1548478661576 : Int)-1) * 6104106174913067610193776210020049195479505782200126680667560261866055232576407460526688624210701526181798912291938367671028941409537228800000000000000000000 < (8596615007121088135639125965336393134295841284532437349346278031167210660368438471592316864906217269746704594506468538311178396635112474022266187981192236969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217672542594056174003084370530368339877339776913785720722535954260912397558405403646799788119848086013710686230031804068975436705867055567083742959914450943 rfl
  have hInt118 : (8596615007121088135639125965336393134295841284532437349346278031167210660368438471592316864906217269746704594506468538311178396635112474022266187981192236969 : Int) * 1099511627776 ≤ (1548478661576 : Int) * 6104106174913067610193776210020049195479505782200126680667560261866055232576407460526688624210701526181798912291938367671028941409537228800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3886433632319011436190691839489680855602166005286340959945024307605142835018002056879888836090853440168088226061906563602053504703670173232916257040085549056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2))))) + ((q11EdgeS002G031082P01LogUp - q11EdgeS002G031082P01LogDown) / q11EdgeS002G031082P01LogDown)) + ((q11EdgeS002G031082P01LogK : Rat) * L2.hi))) = N3.frac (1548478661576) 1099511627776 := root129_rup_cert (1548478661576 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G031082P01LogPositive.lo = N3.frac (774239330787) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G031082P01LogPositive.hi = N3.frac (193559832697) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1548478661574 : Int) * 549755813888 = (774239330787 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2))))) + ((q11EdgeS002G031082P01LogK : Rat) * L2.lo))) = q11EdgeS002G031082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1548478661576 : Int) * 137438953472 = (193559832697 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P01LogY * q11EdgeS002G031082P01LogP6) / ((1 : Rat) - (q11EdgeS002G031082P01LogY ^ 2))))) + ((q11EdgeS002G031082P01LogUp - q11EdgeS002G031082P01LogDown) / q11EdgeS002G031082P01LogDown)) + ((q11EdgeS002G031082P01LogK : Rat) * L2.hi))) = q11EdgeS002G031082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G031082P01LogValue : QI := ⟨((774239330787 : Rat) / 549755813888), ((193559832697 : Rat) / 137438953472)⟩
theorem q11EdgeS002G031082P01LogValue_exact : logI q11EdgeS002G031082P01LogArgument = q11EdgeS002G031082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082P01LogArgument q11EdgeS002G031082P01LogK q11EdgeS002G031082P01LogPositive q11EdgeS002G031082P01LogValue q11EdgeS002G031082P01LogK_exact q11EdgeS002G031082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P01LogArgument = N3.frac (66391356217082503682880040197922369009) (16236044374139458933275628063506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16236044374139458933275628063506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16236044374139458933275628063506249999 rfl
  have hInt7 : (0 : Int) * 16236044374139458933275628063506250000 < (66391356217082503682880040197922369009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66391356217082503682880040197922369008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P01LogPositive.lo = N3.frac (774239330787) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G031082P01LogPositive.hi = N3.frac (193559832697) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G031082P01LogValue.lo = N3.frac (774239330787) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G031082P01LogValue.hi = N3.frac (193559832697) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (774239330787 : Int) * 549755813888 = (774239330787 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G031082P01LogPositive.lo = q11EdgeS002G031082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (193559832697 : Int) * 137438953472 = (193559832697 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G031082P01LogPositive.hi = q11EdgeS002G031082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082P01AtanMagnitude : Rat := ((8110160422498782247 : Rat) / 785273289000000000)
def q11EdgeS002G031082P01AtanReduced : Rat := ((785273289000000000 : Rat) / 8110160422498782247)
def q11EdgeS002G031082P01AtanRatio : Rat := ((785273289000000000 : Rat) / 8110160422498782247)
def q11EdgeS002G031082P01AtanDown : Rat := ((53230581595 : Rat) / 549755813888)
def q11EdgeS002G031082P01AtanUp : Rat := ((106461163191 : Rat) / 1099511627776)
def q11EdgeS002G031082P01AtanIndex : Nat := 0
theorem q11EdgeS002G031082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082P01AtanArgument = q11EdgeS002G031082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082P01AtanArgument = N3.frac (8110160422498782247) (785273289000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (785273289000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785273288999999999 rfl
  have hInt5 : (0 : Int) * 785273289000000000 ≤ (8110160422498782247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8110160422498782247 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082P01AtanMagnitude = N3.frac (8110160422498782247) (785273289000000000) := rfl
  have hInt8 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8110160422498782247 : Int) * 785273289000000000 = (8110160422498782247 : Int) * 785273289000000000 := rfl
  have hBridge11 : q11EdgeS002G031082P01AtanArgument = q11EdgeS002G031082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082P01AtanMagnitude = q11EdgeS002G031082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G031082P01AtanMagnitude = N3.frac (8110160422498782247) (785273289000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (785273289000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785273288999999999 rfl
  have hInt5 : (1 : Int) * 785273289000000000 < (8110160422498782247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7324887133498782246 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 785273289000000000 * (8110160422498782247 : Int) = (785273289000000000 : Int) * 1 * (8110160422498782247 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082P01AtanMagnitude) = N3.frac (785273289000000000) (8110160422498782247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082P01AtanReduced = N3.frac (785273289000000000) (8110160422498782247) := rfl
  have hInt14 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (785273289000000000 : Int) * 8110160422498782247 = (785273289000000000 : Int) * 8110160422498782247 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082P01AtanMagnitude) = q11EdgeS002G031082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082P01AtanIndex_exact : atIdx q11EdgeS002G031082P01AtanReduced = q11EdgeS002G031082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G031082P01AtanReduced = N3.frac (785273289000000000) (8110160422498782247) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8110160422498782247 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8110160422498782246 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (785273289000000000 : Int) * 8 < (1 : Int) * 8110160422498782247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1827974110498782246 rfl
  have hBridge13 : q11EdgeS002G031082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G031082P01AtanIndex]
theorem q11EdgeS002G031082P01AtanRatio_exact : (q11EdgeS002G031082P01AtanReduced - (q11EdgeS002G031082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082P01AtanReduced * ((q11EdgeS002G031082P01AtanIndex : Rat) / 4)) = q11EdgeS002G031082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G031082P01AtanReduced = N3.frac (785273289000000000) (8110160422498782247) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G031082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G031082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G031082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((785273289000000000 : Int) * 1 - (0 : Int) * 8110160422498782247) * (8110160422498782247 : Int) = (785273289000000000 : Int) * 8110160422498782247 * 1 := rfl
  have hBridge16 : (q11EdgeS002G031082P01AtanReduced - ((q11EdgeS002G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (785273289000000000) (8110160422498782247) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (785273289000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8110160422498782247 * 1 := rfl
  have hBridge22 : (q11EdgeS002G031082P01AtanReduced * ((q11EdgeS002G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082P01AtanReduced * ((q11EdgeS002G031082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (785273289000000000 : Int) * 1 * (8110160422498782247 : Int) = (785273289000000000 : Int) * 8110160422498782247 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P01AtanReduced - ((q11EdgeS002G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P01AtanReduced * ((q11EdgeS002G031082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (785273289000000000) (8110160422498782247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082P01AtanRatio = N3.frac (785273289000000000) (8110160422498782247) := rfl
  have hInt35 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8110160422498782247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (785273289000000000 : Int) * 8110160422498782247 = (785273289000000000 : Int) * 8110160422498782247 := rfl
  have hBridge38 : ((q11EdgeS002G031082P01AtanReduced - ((q11EdgeS002G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P01AtanReduced * ((q11EdgeS002G031082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082P01AtanDown_exact : rdn q11EdgeS002G031082P01AtanRatio = q11EdgeS002G031082P01AtanDown := by
  have hBridge1 : q11EdgeS002G031082P01AtanRatio = N3.frac (785273289000000000) (8110160422498782247) := rfl
  have hInt2 : 0 < (8110160422498782247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (106461163190 : Int) * 8110160422498782247 ≤ (785273289000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681070889858112070 rfl
  have hInt4 : (785273289000000000 : Int) * 1099511627776 < ((106461163190 : Int)+1) * 8110160422498782247 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7429089532640670176 rfl
  have hBridge5 : (rdn q11EdgeS002G031082P01AtanRatio) = N3.frac (106461163190) 1099511627776 := root129_rdn_cert (106461163190 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106461163190 : Int) * 549755813888 = (53230581595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082P01AtanRatio) = q11EdgeS002G031082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082P01AtanUp_exact : rup q11EdgeS002G031082P01AtanRatio = q11EdgeS002G031082P01AtanUp := by
  have hBridge1 : q11EdgeS002G031082P01AtanRatio = N3.frac (785273289000000000) (8110160422498782247) := rfl
  have hInt2 : 0 < (8110160422498782247 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((106461163191 : Int)-1) * 8110160422498782247 < (785273289000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681070889858112069 rfl
  have hInt4 : (785273289000000000 : Int) * 1099511627776 ≤ (106461163191 : Int) * 8110160422498782247 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7429089532640670177 rfl
  have hBridge5 : (rup q11EdgeS002G031082P01AtanRatio) = N3.frac (106461163191) 1099511627776 := root129_rup_cert (106461163191 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P01AtanUp = N3.frac (106461163191) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106461163191 : Int) * 1099511627776 = (106461163191 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082P01AtanRatio) = q11EdgeS002G031082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082P01AtanH0 : Rat := ((1742127032529211463082600143459807192662735342197308227036682500044749956125084124969462433740495041883288887246983614457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G031082P01AtanH1 : Rat := ((1916624749339618695986053084923347134752051276033796506759753917324790411934295471922113962455391 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G031082P01AtanH2 : Rat := ((19004450864433401255588387911085530087711041457127141318511978974951838637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G031082P01AtanH3 : Rat := ((8977606601540304869593671021464139884011438229839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G031082P01AtanH4 : Rat := ((3299044550587752655745759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G031082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P01AtanP1 : Rat := ((2833494816941952744025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G031082P01AtanP2 : Rat := ((8028692877636910291110899920776227173200625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G031082P01AtanP3 : Rat := ((22749259655602956927143847012948924137264627359243097660595015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G031082P01AtanP4 : Rat := ((64459909323417651364465811940914890115458632840855058403685829537315033082206500390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G031082P01AtanP5 : Rat := ((182646818968452171010905142637692596375406069530247769270039436677295328103982912241005978944641453134765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G031082P01AtanP6 : Rat := ((517528814878044366418116143522333195337852055459133125639877676942725295681798253510332788681773052429401738162555918593994140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G031082P01AtanH6_exact : hsum (-q11EdgeS002G031082P01AtanDown ^ 2) 6 0 = q11EdgeS002G031082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge8 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (-2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082P01AtanH5_exact : hsum (-q11EdgeS002G031082P01AtanDown ^ 2) 5 1 = q11EdgeS002G031082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge8 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (-2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2833494816941952744025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH6)) = q11EdgeS002G031082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P01AtanDown ^ 2) 5 0 q11EdgeS002G031082P01AtanH6 q11EdgeS002G031082P01AtanH5 q11EdgeS002G031082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3c2153582aa70b76 : q11EdgeS002G031082P01AtanH4 = N3.frac (3299044550587752655745759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanH4_exact : hsum (-q11EdgeS002G031082P01AtanDown ^ 2) 4 2 = q11EdgeS002G031082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge8 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (-2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P01AtanH4 = N3.frac (3299044550587752655745759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3c2153582aa70b76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2833494816941952744025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2833494816941952744025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH5) = N3.frac (-2833494816941952744025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2833494816941952744025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3299044550587752655745759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH5)) = N3.frac (3299044550587752655745759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3299044550587752655745759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3299044550587752655745759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH5)) = q11EdgeS002G031082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P01AtanDown ^ 2) 4 1 q11EdgeS002G031082P01AtanH5 q11EdgeS002G031082P01AtanH4 q11EdgeS002G031082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_581b6b02a07f740e : q11EdgeS002G031082P01AtanH3 = N3.frac (8977606601540304869593671021464139884011438229839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanH3_exact : hsum (-q11EdgeS002G031082P01AtanDown ^ 2) 3 3 = q11EdgeS002G031082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge8 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (-2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P01AtanH3 = N3.frac (8977606601540304869593671021464139884011438229839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_581b6b02a07f740e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P01AtanH4 = N3.frac (3299044550587752655745759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3c2153582aa70b76
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2833494816941952744025 : Int) * (3299044550587752655745759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9347825634950990970232697281123042872806339975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH4) = N3.frac (-9347825634950990970232697281123042872806339975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9347825634950990970232697281123042872806339975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8977606601540304869593671021464139884011438229839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH4)) = N3.frac (8977606601540304869593671021464139884011438229839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8977606601540304869593671021464139884011438229839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8977606601540304869593671021464139884011438229839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH4)) = q11EdgeS002G031082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P01AtanDown ^ 2) 3 2 q11EdgeS002G031082P01AtanH4 q11EdgeS002G031082P01AtanH3 q11EdgeS002G031082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8aa4b58b307a0203 : q11EdgeS002G031082P01AtanH2 = N3.frac (19004450864433401255588387911085530087711041457127141318511978974951838637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanH2_exact : hsum (-q11EdgeS002G031082P01AtanDown ^ 2) 2 4 = q11EdgeS002G031082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge8 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (-2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P01AtanH2 = N3.frac (19004450864433401255588387911085530087711041457127141318511978974951838637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8aa4b58b307a0203
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P01AtanH3 = N3.frac (8977606601540304869593671021464139884011438229839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_581b6b02a07f740e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2833494816941952744025 : Int) * (8977606601540304869593671021464139884011438229839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-25438001774008312636151067829276893296686522745834042479707634683961975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH3) = N3.frac (-25438001774008312636151067829276893296686522745834042479707634683961975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-25438001774008312636151067829276893296686522745834042479707634683961975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19004450864433401255588387911085530087711041457127141318511978974951838637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH3)) = N3.frac (19004450864433401255588387911085530087711041457127141318511978974951838637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19004450864433401255588387911085530087711041457127141318511978974951838637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19004450864433401255588387911085530087711041457127141318511978974951838637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH3)) = q11EdgeS002G031082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P01AtanDown ^ 2) 2 3 q11EdgeS002G031082P01AtanH3 q11EdgeS002G031082P01AtanH2 q11EdgeS002G031082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a4920c6f7cfb7c86 : q11EdgeS002G031082P01AtanH1 = N3.frac (1916624749339618695986053084923347134752051276033796506759753917324790411934295471922113962455391) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanH1_exact : hsum (-q11EdgeS002G031082P01AtanDown ^ 2) 1 5 = q11EdgeS002G031082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge8 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (-2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P01AtanH1 = N3.frac (1916624749339618695986053084923347134752051276033796506759753917324790411934295471922113962455391) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a4920c6f7cfb7c86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P01AtanH2 = N3.frac (19004450864433401255588387911085530087711041457127141318511978974951838637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8aa4b58b307a0203
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2833494816941952744025 : Int) * (19004450864433401255588387911085530087711041457127141318511978974951838637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-10769802604640011175079782753084656158982882811464391122146908483540668750579399387668233178785 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH2) = N3.frac (-10769802604640011175079782753084656158982882811464391122146908483540668750579399387668233178785) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-10769802604640011175079782753084656158982882811464391122146908483540668750579399387668233178785 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1916624749339618695986053084923347134752051276033796506759753917324790411934295471922113962455391 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH2)) = N3.frac (1916624749339618695986053084923347134752051276033796506759753917324790411934295471922113962455391) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1916624749339618695986053084923347134752051276033796506759753917324790411934295471922113962455391 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1916624749339618695986053084923347134752051276033796506759753917324790411934295471922113962455391 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH2)) = q11EdgeS002G031082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P01AtanDown ^ 2) 1 4 q11EdgeS002G031082P01AtanH2 q11EdgeS002G031082P01AtanH1 q11EdgeS002G031082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_90593ca7578a6d40 : q11EdgeS002G031082P01AtanH0 = N3.frac (1742127032529211463082600143459807192662735342197308227036682500044749956125084124969462433740495041883288887246983614457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanH0_exact : hsum (-q11EdgeS002G031082P01AtanDown ^ 2) 0 6 = q11EdgeS002G031082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge8 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (-2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P01AtanH0 = N3.frac (1742127032529211463082600143459807192662735342197308227036682500044749956125084124969462433740495041883288887246983614457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_90593ca7578a6d40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P01AtanH1 = N3.frac (1916624749339618695986053084923347134752051276033796506759753917324790411934295471922113962455391) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a4920c6f7cfb7c86
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2833494816941952744025 : Int) * (1916624749339618695986053084923347134752051276033796506759753917324790411934295471922113962455391 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-5430746293276478940399843061762366820161253926375263580160209020356295884360160067983103196160736617766677379104288775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH1) = N3.frac (-5430746293276478940399843061762366820161253926375263580160209020356295884360160067983103196160736617766677379104288775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-5430746293276478940399843061762366820161253926375263580160209020356295884360160067983103196160736617766677379104288775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1742127032529211463082600143459807192662735342197308227036682500044749956125084124969462433740495041883288887246983614457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH1)) = N3.frac (1742127032529211463082600143459807192662735342197308227036682500044749956125084124969462433740495041883288887246983614457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1742127032529211463082600143459807192662735342197308227036682500044749956125084124969462433740495041883288887246983614457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1742127032529211463082600143459807192662735342197308227036682500044749956125084124969462433740495041883288887246983614457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P01AtanDown ^ 2)) * q11EdgeS002G031082P01AtanH1)) = q11EdgeS002G031082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P01AtanDown ^ 2) 0 5 q11EdgeS002G031082P01AtanH1 q11EdgeS002G031082P01AtanH0 q11EdgeS002G031082P01AtanH1_exact hBridge33
theorem q11EdgeS002G031082P01AtanP0_exact : (q11EdgeS002G031082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G031082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cd38c9cbe248e78e : q11EdgeS002G031082P01AtanP1 = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanP1_exact : (q11EdgeS002G031082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G031082P01AtanP1 = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd38c9cbe248e78e
  have hBridge2 : q11EdgeS002G031082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge10 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2833494816941952744025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P01AtanP0 * (q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2833494816941952744025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2833494816941952744025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P01AtanP0 * (q11EdgeS002G031082P01AtanDown ^ 2)) = q11EdgeS002G031082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01AtanDown ^ 2) 0 q11EdgeS002G031082P01AtanP0 q11EdgeS002G031082P01AtanP1 q11EdgeS002G031082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_18024ec0b0b08a76 : q11EdgeS002G031082P01AtanP2 = N3.frac (8028692877636910291110899920776227173200625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanP2_exact : (q11EdgeS002G031082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G031082P01AtanP2 = N3.frac (8028692877636910291110899920776227173200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_18024ec0b0b08a76
  have hBridge2 : q11EdgeS002G031082P01AtanP1 = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cd38c9cbe248e78e
  have hBridge3 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge10 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2833494816941952744025 : Int) * (2833494816941952744025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8028692877636910291110899920776227173200625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P01AtanP1 * (q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (8028692877636910291110899920776227173200625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8028692877636910291110899920776227173200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8028692877636910291110899920776227173200625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P01AtanP1 * (q11EdgeS002G031082P01AtanDown ^ 2)) = q11EdgeS002G031082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01AtanDown ^ 2) 1 q11EdgeS002G031082P01AtanP1 q11EdgeS002G031082P01AtanP2 q11EdgeS002G031082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8ca8e59e2b66edab : q11EdgeS002G031082P01AtanP3 = N3.frac (22749259655602956927143847012948924137264627359243097660595015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanP3_exact : (q11EdgeS002G031082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G031082P01AtanP3 = N3.frac (22749259655602956927143847012948924137264627359243097660595015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8ca8e59e2b66edab
  have hBridge2 : q11EdgeS002G031082P01AtanP2 = N3.frac (8028692877636910291110899920776227173200625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_18024ec0b0b08a76
  have hBridge3 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge10 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8028692877636910291110899920776227173200625 : Int) * (2833494816941952744025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (22749259655602956927143847012948924137264627359243097660595015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P01AtanP2 * (q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (22749259655602956927143847012948924137264627359243097660595015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22749259655602956927143847012948924137264627359243097660595015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (22749259655602956927143847012948924137264627359243097660595015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P01AtanP2 * (q11EdgeS002G031082P01AtanDown ^ 2)) = q11EdgeS002G031082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01AtanDown ^ 2) 2 q11EdgeS002G031082P01AtanP2 q11EdgeS002G031082P01AtanP3 q11EdgeS002G031082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_299cf2efb625f15a : q11EdgeS002G031082P01AtanP4 = N3.frac (64459909323417651364465811940914890115458632840855058403685829537315033082206500390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanP4_exact : (q11EdgeS002G031082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G031082P01AtanP4 = N3.frac (64459909323417651364465811940914890115458632840855058403685829537315033082206500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_299cf2efb625f15a
  have hBridge2 : q11EdgeS002G031082P01AtanP3 = N3.frac (22749259655602956927143847012948924137264627359243097660595015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8ca8e59e2b66edab
  have hBridge3 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge10 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22749259655602956927143847012948924137264627359243097660595015625 : Int) * (2833494816941952744025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (64459909323417651364465811940914890115458632840855058403685829537315033082206500390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P01AtanP3 * (q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (64459909323417651364465811940914890115458632840855058403685829537315033082206500390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64459909323417651364465811940914890115458632840855058403685829537315033082206500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (64459909323417651364465811940914890115458632840855058403685829537315033082206500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P01AtanP3 * (q11EdgeS002G031082P01AtanDown ^ 2)) = q11EdgeS002G031082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01AtanDown ^ 2) 3 q11EdgeS002G031082P01AtanP3 q11EdgeS002G031082P01AtanP4 q11EdgeS002G031082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_964d49595de7cb07 : q11EdgeS002G031082P01AtanP5 = N3.frac (182646818968452171010905142637692596375406069530247769270039436677295328103982912241005978944641453134765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanP5_exact : (q11EdgeS002G031082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G031082P01AtanP5 = N3.frac (182646818968452171010905142637692596375406069530247769270039436677295328103982912241005978944641453134765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_964d49595de7cb07
  have hBridge2 : q11EdgeS002G031082P01AtanP4 = N3.frac (64459909323417651364465811940914890115458632840855058403685829537315033082206500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_299cf2efb625f15a
  have hBridge3 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge10 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64459909323417651364465811940914890115458632840855058403685829537315033082206500390625 : Int) * (2833494816941952744025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (182646818968452171010905142637692596375406069530247769270039436677295328103982912241005978944641453134765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P01AtanP4 * (q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (182646818968452171010905142637692596375406069530247769270039436677295328103982912241005978944641453134765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182646818968452171010905142637692596375406069530247769270039436677295328103982912241005978944641453134765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (182646818968452171010905142637692596375406069530247769270039436677295328103982912241005978944641453134765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P01AtanP4 * (q11EdgeS002G031082P01AtanDown ^ 2)) = q11EdgeS002G031082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01AtanDown ^ 2) 4 q11EdgeS002G031082P01AtanP4 q11EdgeS002G031082P01AtanP5 q11EdgeS002G031082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_40bfbe6fe8e74df0 : q11EdgeS002G031082P01AtanP6 = N3.frac (517528814878044366418116143522333195337852055459133125639877676942725295681798253510332788681773052429401738162555918593994140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanP6_exact : (q11EdgeS002G031082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G031082P01AtanP6 = N3.frac (517528814878044366418116143522333195337852055459133125639877676942725295681798253510332788681773052429401738162555918593994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40bfbe6fe8e74df0
  have hBridge2 : q11EdgeS002G031082P01AtanP5 = N3.frac (182646818968452171010905142637692596375406069530247769270039436677295328103982912241005978944641453134765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_964d49595de7cb07
  have hBridge3 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (53230581595 : Int) * (53230581595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2833494816941952744025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P01AtanDown ^ 2) = (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanDown) := pow_two q11EdgeS002G031082P01AtanDown
  have hBridge10 : (q11EdgeS002G031082P01AtanDown ^ 2) = N3.frac (2833494816941952744025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182646818968452171010905142637692596375406069530247769270039436677295328103982912241005978944641453134765625 : Int) * (2833494816941952744025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (517528814878044366418116143522333195337852055459133125639877676942725295681798253510332788681773052429401738162555918593994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P01AtanP5 * (q11EdgeS002G031082P01AtanDown ^ 2)) = N3.frac (517528814878044366418116143522333195337852055459133125639877676942725295681798253510332788681773052429401738162555918593994140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (517528814878044366418116143522333195337852055459133125639877676942725295681798253510332788681773052429401738162555918593994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (517528814878044366418116143522333195337852055459133125639877676942725295681798253510332788681773052429401738162555918593994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P01AtanP5 * (q11EdgeS002G031082P01AtanDown ^ 2)) = q11EdgeS002G031082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P01AtanDown ^ 2) 5 q11EdgeS002G031082P01AtanP5 q11EdgeS002G031082P01AtanP6 q11EdgeS002G031082P01AtanP5_exact hBridge19
def q11EdgeS002G031082P01AtanSeries : QI := ⟨((364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505 : Rat) / (9009 * 2 ^ 507)), ((364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G031082P01AtanShifted : QI := ⟨((364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505 : Rat) / (9009 * 2 ^ 507)), ((364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G031082P01AtanPositive : QI := ⟨((530715662017003319258197025819367162532595899654425835094164227239790000097167758809753586443148092471985054000129885141951092707858512231985468527368828591702665276663721 : Rat) / (859165191650390625 * 2 ^ 507)), ((530715662017334365085176554220931120237819199774227370064494134070303433828321931244649698189760459667998224546555104701559877727403420541714607380828540550192193884149847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G031082P01AtanValue : QI := ⟨((1620978503875 : Rat) / 1099511627776), ((1620978503877 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_968d43b0760b0d08 : q11EdgeS002G031082P01AtanSeries.lo = N3.frac (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfe3a7b8681d0c7a : q11EdgeS002G031082P01AtanSeries.hi = N3.frac (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanSeries_exact : atser q11EdgeS002G031082P01AtanRatio = q11EdgeS002G031082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082P01AtanRatio q11EdgeS002G031082P01AtanDown q11EdgeS002G031082P01AtanUp q11EdgeS002G031082P01AtanH0 q11EdgeS002G031082P01AtanP6 q11EdgeS002G031082P01AtanSeries
    q11EdgeS002G031082P01AtanDown_exact q11EdgeS002G031082P01AtanUp_exact q11EdgeS002G031082P01AtanH0_exact q11EdgeS002G031082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P01AtanDown = N3.frac (53230581595) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G031082P01AtanUp = N3.frac (106461163191) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G031082P01AtanH0 = N3.frac (1742127032529211463082600143459807192662735342197308227036682500044749956125084124969462433740495041883288887246983614457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_90593ca7578a6d40
  have hBridge7 : q11EdgeS002G031082P01AtanP6 = N3.frac (517528814878044366418116143522333195337852055459133125639877676942725295681798253510332788681773052429401738162555918593994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40bfbe6fe8e74df0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (53230581595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53230581595 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G031082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (53230581595 : Int) * (1742127032529211463082600143459807192662735342197308227036682500044749956125084124969462433740495041883288887246983614457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (92734435153901410006627677161195972372001618948724062168640912876740653690888960540426146962510702382661351579557316206981360118915 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanH0) = N3.frac (92734435153901410006627677161195972372001618948724062168640912876740653690888960540426146962510702382661351579557316206981360118915) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (53230581595 : Int) * (517528814878044366418116143522333195337852055459133125639877676942725295681798253510332788681773052429401738162555918593994140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (27548359808129390620649609263952287859208607430155851032340895268318788993460463089810264683529012956615482200296758198467782779490966796875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanP6) = N3.frac (27548359808129390620649609263952287859208607430155851032340895268318788993460463089810264683529012956615482200296758198467782779490966796875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27548359808129390620649609263952287859208607430155851032340895268318788993460463089810264683529012956615482200296758198467782779490966796875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (27548359808129390620649609263952287859208607430155851032340895268318788993460463089810264683529012956615482200296758198467782779490966796875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanP6) / (13 : Rat)) = N3.frac (27548359808129390620649609263952287859208607430155851032340895268318788993460463089810264683529012956615482200296758198467782779490966796875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((92734435153901410006627677161195972372001618948724062168640912876740653690888960540426146962510702382661351579557316206981360118915 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (27548359808129390620649609263952287859208607430155851032340895268318788993460463089810264683529012956615482200296758198467782779490966796875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanH0) - ((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanP6) / (13 : Rat))) = N3.frac (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((92734435153901410006627677161195972372001618948724062168640912876740653690888960540426146962510702382661351579557316206981360118915 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (27548359808129390620649609263952287859208607430155851032340895268318788993460463089810264683529012956615482200296758198467782779490966796875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (364354422331041404083106715512654780935906834639324372109585086412089142893071721179964003920709217800695339013651611705054083393532122546683683106011221255 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanH0) + ((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanP6) / (13 : Rat))) = N3.frac (364354422331041404083106715512654780935906834639324372109585086412089142893071721179964003920709217800695339013651611705054083393532122546683683106011221255) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((106461163191 : Int) * 549755813888 - (53230581595 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G031082P01AtanUp - q11EdgeS002G031082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((364354422331041404083106715512654780935906834639324372109585086412089142893071721179964003920709217800695339013651611705054083393532122546683683106011221255 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanH0) + ((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P01AtanUp - q11EdgeS002G031082P01AtanDown)) = N3.frac (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G031082P01AtanSeries.lo = N3.frac (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_968d43b0760b0d08
  have hBridge52 : q11EdgeS002G031082P01AtanSeries.hi = N3.frac (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfe3a7b8681d0c7a
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanH0) - ((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanP6) / (13 : Rat))) = q11EdgeS002G031082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanH0) + ((q11EdgeS002G031082P01AtanDown * q11EdgeS002G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P01AtanUp - q11EdgeS002G031082P01AtanDown)) = q11EdgeS002G031082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0a463ea966d36719 : q11EdgeS002G031082P01AtanShifted.lo = N3.frac (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_09b4039b8970b02d : q11EdgeS002G031082P01AtanShifted.hi = N3.frac (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanShifted_exact : atanS q11EdgeS002G031082P01AtanReduced = q11EdgeS002G031082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082P01AtanReduced q11EdgeS002G031082P01AtanRatio q11EdgeS002G031082P01AtanIndex q11EdgeS002G031082P01AtanSeries q11EdgeS002G031082P01AtanShifted
    q11EdgeS002G031082P01AtanIndex_exact q11EdgeS002G031082P01AtanRatio_exact q11EdgeS002G031082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P01AtanSeries.lo = N3.frac (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_968d43b0760b0d08
  have hBridge5 : q11EdgeS002G031082P01AtanSeries.hi = N3.frac (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bfe3a7b8681d0c7a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G031082P01AtanSeries.lo) = N3.frac (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G031082P01AtanSeries.hi) = N3.frac (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G031082P01AtanShifted.lo = N3.frac (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a463ea966d36719
  have hBridge17 : q11EdgeS002G031082P01AtanShifted.hi = N3.frac (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09b4039b8970b02d
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G031082P01AtanSeries.lo) = q11EdgeS002G031082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G031082P01AtanSeries.hi) = q11EdgeS002G031082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G031082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8a5575b1d6ed986c : q11EdgeS002G031082P01AtanPositive.lo = N3.frac (530715662017003319258197025819367162532595899654425835094164227239790000097167758809753586443148092471985054000129885141951092707858512231985468527368828591702665276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_449d746590700b30 : q11EdgeS002G031082P01AtanPositive.hi = N3.frac (530715662017334365085176554220931120237819199774227370064494134070303433828321931244649698189760459667998224546555104701559877727403420541714607380828540550192193884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P01AtanPositive_exact : atanP q11EdgeS002G031082P01AtanMagnitude = q11EdgeS002G031082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082P01AtanMagnitude q11EdgeS002G031082P01AtanReduced q11EdgeS002G031082P01AtanShifted q11EdgeS002G031082P01AtanPositive
    q11EdgeS002G031082P01AtanReduced_exact q11EdgeS002G031082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P01AtanMagnitude = N3.frac (8110160422498782247) (785273289000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (785273289000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785273288999999999 rfl
  have hInt7 : (1 : Int) * 785273289000000000 < (8110160422498782247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7324887133498782246 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082P01AtanShifted.lo = N3.frac (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a463ea966d36719
  have hBridge24 : q11EdgeS002G031082P01AtanShifted.hi = N3.frac (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09b4039b8970b02d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (364354422334474489128247923277854586776142019606180954222288788206289600052405824450841356029066619861547267623048447742953589285336943202554619160982457607 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530715662017003319258197025819367162532595899654425835094164227239790000097167758809753586443148092471985054000129885141951092707858512231985468527368828591702665276663721 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P01AtanShifted.hi) = N3.frac (530715662017003319258197025819367162532595899654425835094164227239790000097167758809753586443148092471985054000129885141951092707858512231985468527368828591702665276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (364354422331003222056412648177254560577466996768351508979686890402558318412229831338419067718866740773843967801693742646724472086669046199751308626030752505 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (530715662017334365085176554220931120237819199774227370064494134070303433828321931244649698189760459667998224546555104701559877727403420541714607380828540550192193884149847 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P01AtanShifted.lo) = N3.frac (530715662017334365085176554220931120237819199774227370064494134070303433828321931244649698189760459667998224546555104701559877727403420541714607380828540550192193884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082P01AtanPositive.lo = N3.frac (530715662017003319258197025819367162532595899654425835094164227239790000097167758809753586443148092471985054000129885141951092707858512231985468527368828591702665276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a5575b1d6ed986c
  have hBridge46 : q11EdgeS002G031082P01AtanPositive.hi = N3.frac (530715662017334365085176554220931120237819199774227370064494134070303433828321931244649698189760459667998224546555104701559877727403420541714607380828540550192193884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_449d746590700b30
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (530715662017003319258197025819367162532595899654425835094164227239790000097167758809753586443148092471985054000129885141951092707858512231985468527368828591702665276663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530715662017003319258197025819367162532595899654425835094164227239790000097167758809753586443148092471985054000129885141951092707858512231985468527368828591702665276663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P01AtanShifted.hi) = q11EdgeS002G031082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (530715662017334365085176554220931120237819199774227370064494134070303433828321931244649698189760459667998224546555104701559877727403420541714607380828540550192193884149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (530715662017334365085176554220931120237819199774227370064494134070303433828321931244649698189760459667998224546555104701559877727403420541714607380828540550192193884149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P01AtanShifted.lo) = q11EdgeS002G031082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082P01AtanValue_exact : atanI q11EdgeS002G031082P01AtanArgument = q11EdgeS002G031082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082P01AtanArgument q11EdgeS002G031082P01AtanMagnitude q11EdgeS002G031082P01AtanPositive q11EdgeS002G031082P01AtanValue
    q11EdgeS002G031082P01AtanMagnitude_exact q11EdgeS002G031082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P01AtanArgument = N3.frac (8110160422498782247) (785273289000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (785273289000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785273288999999999 rfl
  have hInt7 : (0 : Int) * 785273289000000000 ≤ (8110160422498782247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8110160422498782247 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P01AtanPositive.lo = N3.frac (530715662017003319258197025819367162532595899654425835094164227239790000097167758809753586443148092471985054000129885141951092707858512231985468527368828591702665276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a5575b1d6ed986c
  have hBridge10 : q11EdgeS002G031082P01AtanPositive.hi = N3.frac (530715662017334365085176554220931120237819199774227370064494134070303433828321931244649698189760459667998224546555104701559877727403420541714607380828540550192193884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_449d746590700b30
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1620978503875 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (530715662017003319258197025819367162532595899654425835094164227239790000097167758809753586443148092471985054000129885141951092707858512231985468527368828591702665276663721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 291600974554698519493477661537085267782829768418083675147933332523053942330180522528325967612420078633283624793725165212879996960845431210781347018927185742201263275114496 rfl
  have hInt13 : (530715662017003319258197025819367162532595899654425835094164227239790000097167758809753586443148092471985054000129885141951092707858512231985468527368828591702665276663721 : Int) * 1099511627776 < ((1620978503875 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 68384083874700187866737499335959663397830976122956006107620524107537724806168513908971154723567110719406049733926063787633165444206833266970565884548014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G031082P01AtanPositive.lo) = N3.frac (1620978503875) 1099511627776 := root129_rdn_cert (1620978503875 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1620978503877 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (530715662017334365085176554220931120237819199774227370064494134070303433828321931244649698189760459667998224546555104701559877727403420541714607380828540550192193884149847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 295604652216013142365673021306928628887730549167867716844625943468891572300644698061987154657498894315286486109723014801832944918747405159243658830366527210190240871350271 rfl
  have hInt17 : (530715662017334365085176554220931120237819199774227370064494134070303433828321931244649698189760459667998224546555104701559877727403420541714607380828540550192193884149847 : Int) * 1099511627776 ≤ (1620978503877 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64380406213385564994542139566116302292930195373171964410927913161700094835704338375309967678488295037403188417928214198680217486304859318508254073108672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G031082P01AtanPositive.hi) = N3.frac (1620978503877) 1099511627776 := root129_rup_cert (1620978503877 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082P01AtanValue.lo = N3.frac (1620978503875) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G031082P01AtanValue.hi = N3.frac (1620978503877) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1620978503875 : Int) * 1099511627776 = (1620978503875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082P01AtanPositive.lo) = q11EdgeS002G031082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1620978503877 : Int) * 1099511627776 = (1620978503877 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082P01AtanPositive.hi) = q11EdgeS002G031082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082P01 : EV := ⟨⟨((-338784987499 : Rat) / 1099511627776), ((-42348123437 : Rat) / 137438953472)⟩, ⟨((774239330787 : Rat) / 1099511627776), ((193559832697 : Rat) / 274877906944)⟩, ⟨((1620978503875 : Rat) / 1099511627776), ((1620978503877 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G031082P01AtU_exact : edge q11EdgeS002G031082P01U q11EdgeS002G031082Y = q11EdgeS002G031082P01 := by
  refine q11Edge082_exact q11EdgeS002G031082P01U q11EdgeS002G031082Y q11EdgeS002G031082P01LogArgument q11EdgeS002G031082P01AtanArgument q11EdgeS002G031082P01LogValue q11EdgeS002G031082P01AtanValue q11EdgeS002G031082P01
    q11EdgeS002G031082P01LogArgument_exact q11EdgeS002G031082P01AtanArgument_exact q11EdgeS002G031082P01LogValue_exact q11EdgeS002G031082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P01U = N3.frac (8110160422498782247) (4029397519994702500) := rfl
  have hBridge5 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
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
  have hInt17 : 0 < (4029397519994702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4029397519994702499 rfl
  have hInt18 : (0 : Int) * 4029397519994702500 ≤ (8110160422498782247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8110160422498782247 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082P01LogValue.lo = N3.frac (774239330787) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G031082P01LogValue.hi = N3.frac (193559832697) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (774239330787 : Int) * (1099511627776 : Int) = (774239330787 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.lo) = N3.frac (774239330787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (193559832697 : Int) * (274877906944 : Int) = (193559832697 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.hi) = N3.frac (193559832697) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082P01AtanValue.lo = N3.frac (1620978503875) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G031082P01AtanValue.hi = N3.frac (1620978503877) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((774239330787 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-325272296989 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.lo) - (1 : Rat)) = N3.frac (-325272296989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8110160422498782247 : Int) * (-325272296989 : Int) * (4430369426165952852671856640000 : Int) = (-2638010509575457616537024754283 : Int) * 4029397519994702500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.lo) - (1 : Rat))) = N3.frac (-2638010509575457616537024754283) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (1620978503875 : Int) * (13844904456768602664599552 : Int) = (3977847253550689046484375 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082P01AtanValue.lo) = N3.frac (3977847253550689046484375) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2638010509575457616537024754283 : Int) * 13844904456768602664599552 + (3977847253550689046484375 : Int) * 4430369426165952852671856640000) * (4430369426165952852671856640000 : Int) = (-1365099388439237121662024754283 : Int) * 4430369426165952852671856640000 * 13844904456768602664599552 := rfl
  have hBridge57 : ((q11EdgeS002G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P01AtanValue.lo)) = N3.frac (-1365099388439237121662024754283) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((193559832697 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-81318074247 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.hi) - (1 : Rat)) = N3.frac (-81318074247) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1107592356541488213167964160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8110160422498782247 : Int) * (-81318074247 : Int) * (1107592356541488213167964160000 : Int) = (-659502627391836864028631493009 : Int) * 4029397519994702500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.hi) - (1 : Rat))) = N3.frac (-659502627391836864028631493009) (1107592356541488213167964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (1620978503877 : Int) * (13844904456768602664599552 : Int) = (3977847253555597004540625 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082P01AtanValue.hi) = N3.frac (3977847253555597004540625) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1107592356541488213167964160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1107592356541488213167964160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-659502627391836864028631493009 : Int) * 13844904456768602664599552 + (3977847253555597004540625 : Int) * 1107592356541488213167964160000) * (1107592356541488213167964160000 : Int) = (-341274847107389103665381493009 : Int) * 1107592356541488213167964160000 * 13844904456768602664599552 := rfl
  have hBridge77 : ((q11EdgeS002G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P01AtanValue.hi)) = N3.frac (-341274847107389103665381493009) (1107592356541488213167964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4430369426165952852671856640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-338784987499 : Int) * 4430369426165952852671856640000 ≤ (-1365099388439237121662024754283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 736416985600552425812385595392 rfl
  have hInt80 : (-1365099388439237121662024754283 : Int) * 1099511627776 < ((-338784987499 : Int)+1) * 4430369426165952852671856640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3693952440565400426859471044607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P01AtanValue.lo))) = N3.frac (-338784987499) 1099511627776 := root129_rdn_cert (-338784987499 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1107592356541488213167964160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-338784987496 : Int)-1) * 1107592356541488213167964160000 < (-341274847107389103665381493009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629932011352395308193353302015 rfl
  have hInt84 : (-341274847107389103665381493009 : Int) * 1099511627776 ≤ (-338784987496 : Int) * 1107592356541488213167964160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 477660345189092904974610857984 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P01AtanValue.hi))) = N3.frac (-338784987496) 1099511627776 := root129_rup_cert (-338784987496 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082P01.g.lo = N3.frac (-338784987499) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-338784987499 : Int) * 1099511627776 = (-338784987499 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P01AtanValue.lo))) = q11EdgeS002G031082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082P01.g.hi = N3.frac (-42348123437) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-338784987496 : Int) * 137438953472 = (-42348123437 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P01AtanValue.hi))) = q11EdgeS002G031082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082P01.l.lo = N3.frac (774239330787) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (774239330787 : Int) * 1099511627776 = (774239330787 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.lo) = q11EdgeS002G031082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082P01.l.hi = N3.frac (193559832697) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (193559832697 : Int) * 274877906944 = (193559832697 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P01LogValue.hi) = q11EdgeS002G031082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082P01.a.lo = N3.frac (1620978503875) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1620978503875 : Int) * 1099511627776 = (1620978503875 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G031082P01AtanValue.lo = q11EdgeS002G031082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082P01.a.hi = N3.frac (1620978503877) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1620978503877 : Int) * 1099511627776 = (1620978503877 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G031082P01AtanValue.hi = q11EdgeS002G031082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082P01_exact : edge (q11EdgeS002G031082X - pinnedEdge 1) q11EdgeS002G031082Y = q11EdgeS002G031082P01 := by
  rw [q11EdgeS002G031082P01U_exact]
  exact q11EdgeS002G031082P01AtU_exact

end Li2Lean.P0.Q11Data
end
