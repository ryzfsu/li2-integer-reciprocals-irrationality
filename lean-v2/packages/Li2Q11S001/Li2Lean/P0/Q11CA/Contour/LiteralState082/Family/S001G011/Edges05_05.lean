/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G011.Coordinates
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
def q11EdgeS001G011082P05U : Rat := ((3824496915036882650077 : Rat) / 2503904686854386802500)
def q11EdgeS001G011082P05LogArgument : Rat := ((14677968073959356965350007354786702428105929 : Rat) / 6269538680851364833602589838286174006250000)
def q11EdgeS001G011082P05AtanArgument : Rat := ((3824496915036882650077 : Rat) / 226255211725000000000)
theorem q11EdgeS001G011082P05U_exact : q11EdgeS001G011082X - pinnedEdge 5 = q11EdgeS001G011082P05U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 32 - (28 : Int) * 5007809373708773605000) * (2503904686854386802500 : Int) = (3824496915036882650077 : Int) * 5007809373708773605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G011082X - pinnedEdge 5) = N3.frac (3824496915036882650077) (2503904686854386802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082P05U = N3.frac (3824496915036882650077) (2503904686854386802500) := rfl
  have hInt9 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3824496915036882650077 : Int) * 2503904686854386802500 = (3824496915036882650077 : Int) * 2503904686854386802500 := rfl
  have hBridge12 : (q11EdgeS001G011082X - pinnedEdge 5) = q11EdgeS001G011082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082P05LogArgument_exact : q11EdgeS001G011082P05U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082P05LogArgument := by
  have hBridge1 : q11EdgeS001G011082P05U = N3.frac (3824496915036882650077) (2503904686854386802500) := rfl
  have hInt2 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3824496915036882650077 : Int) * (3824496915036882650077 : Int) * (6269538680851364833602589838286174006250000 : Int) = (14626776653126632387874382354786702428105929 : Int) * 2503904686854386802500 * 2503904686854386802500 := rfl
  have hBridge6 : (q11EdgeS001G011082P05U * q11EdgeS001G011082P05U) = N3.frac (14626776653126632387874382354786702428105929) (6269538680851364833602589838286174006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05U ^ 2) = (q11EdgeS001G011082P05U * q11EdgeS001G011082P05U) := pow_two q11EdgeS001G011082P05U
  have hBridge8 : (q11EdgeS001G011082P05U ^ 2) = N3.frac (14626776653126632387874382354786702428105929) (6269538680851364833602589838286174006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14626776653126632387874382354786702428105929 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 6269538680851364833602589838286174006250000) * (6269538680851364833602589838286174006250000 : Int) = (14677968073959356965350007354786702428105929 : Int) * 6269538680851364833602589838286174006250000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082P05U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (14677968073959356965350007354786702428105929) (6269538680851364833602589838286174006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082P05LogArgument = N3.frac (14677968073959356965350007354786702428105929) (6269538680851364833602589838286174006250000) := rfl
  have hInt23 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14677968073959356965350007354786702428105929 : Int) * 6269538680851364833602589838286174006250000 = (14677968073959356965350007354786702428105929 : Int) * 6269538680851364833602589838286174006250000 := rfl
  have hBridge26 : ((q11EdgeS001G011082P05U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082P05AtanArgument_exact : q11EdgeS001G011082P05U / q11EdgeS001G011082Y = q11EdgeS001G011082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G011082P05U = N3.frac (3824496915036882650077) (2503904686854386802500) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3824496915036882650077 : Int) * 1001561874741754721 * (226255211725000000000 : Int) = (3824496915036882650077 : Int) * 2503904686854386802500 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082P05U / q11EdgeS001G011082Y) = N3.frac (3824496915036882650077) (226255211725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082P05AtanArgument = N3.frac (3824496915036882650077) (226255211725000000000) := rfl
  have hInt10 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3824496915036882650077 : Int) * 226255211725000000000 = (3824496915036882650077 : Int) * 226255211725000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082P05U / q11EdgeS001G011082Y) = q11EdgeS001G011082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082P05LogK : Int := 1
def q11EdgeS001G011082P05LogDown : Rat := ((1287064119943 : Rat) / 1099511627776)
def q11EdgeS001G011082P05LogUp : Rat := ((160883014993 : Rat) / 137438953472)
def q11EdgeS001G011082P05LogY : Rat := ((187552492167 : Rat) / 2386575747719)
theorem q11EdgeS001G011082P05LogK_exact : logRed q11EdgeS001G011082P05LogArgument = q11EdgeS001G011082P05LogK := by
  have hBridge1 : q11EdgeS001G011082P05LogArgument = N3.frac (14677968073959356965350007354786702428105929) (6269538680851364833602589838286174006250000) := rfl
  have hInt2 : (6269538680851364833602589838286174006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1105861618533899205380580091289381744937831 : Int) * 14677968073959356965350007354786702428105929 + (2588994558823491416669779781367064553291710 : Int) * 6269538680851364833602589838286174006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082P05LogArgument.num = (14677968073959356965350007354786702428105929 : Int) ∧ q11EdgeS001G011082P05LogArgument.den = (6269538680851364833602589838286174006250000 : Nat) := N3.canonical hInt2 (-1105861618533899205380580091289381744937831) (2588994558823491416669779781367064553291710) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14677968073959356965350007354786702428105929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14677968073959356965350007354786702428105929 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14677968073959356965350007354786702428105929 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6269538680851364833602589838286174006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6269538680851364833602589838286174006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6269538680851364833602589838286174006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12539077361702729667205179676572348012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14677968073959356965350007354786702428105929 : Int) * 1 * (12539077361702729667205179676572348012500000 : Int) = (14677968073959356965350007354786702428105929 : Int) * 6269538680851364833602589838286174006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082P05LogArgument / pow2z (1 : Int)) = N3.frac (14677968073959356965350007354786702428105929) (12539077361702729667205179676572348012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12539077361702729667205179676572348012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12539077361702729667205179676572348012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14677968073959356965350007354786702428105929 : Int) * 3 ≤ (4 : Int) * 12539077361702729667205179676572348012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6122405224932847772770696641929284765682213 rfl
  have hBridge42 : (q11EdgeS001G011082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12539077361702729667205179676572348012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12539077361702729667205179676572348012499999 rfl
  have hInt45 : (2 : Int) * 12539077361702729667205179676572348012500000 ≤ (14677968073959356965350007354786702428105929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18955749498472611561639662711215411259317787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G011082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G011082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14677968073959356965350007354786702428105929 : Int) - (Nat.log2 6269538680851364833602589838286174006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G011082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G011082P05LogDown_exact : rdn (q11EdgeS001G011082P05LogArgument / pow2z q11EdgeS001G011082P05LogK) = q11EdgeS001G011082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P05LogArgument = N3.frac (14677968073959356965350007354786702428105929) (6269538680851364833602589838286174006250000) := rfl
  have hInt10 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12539077361702729667205179676572348012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14677968073959356965350007354786702428105929 : Int) * 1 * (12539077361702729667205179676572348012500000 : Int) = (14677968073959356965350007354786702428105929 : Int) * 6269538680851364833602589838286174006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P05LogArgument / pow2z q11EdgeS001G011082P05LogK) = N3.frac (14677968073959356965350007354786702428105929) (12539077361702729667205179676572348012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12539077361702729667205179676572348012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287064119943 : Int) * 12539077361702729667205179676572348012500000 ≤ (14677968073959356965350007354786702428105929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6094083135958367396320662528643944059183904 rfl
  have hInt18 : (14677968073959356965350007354786702428105929 : Int) * 1099511627776 < ((1287064119943 : Int)+1) * 12539077361702729667205179676572348012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6444994225744362270884517147928403953316095 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082P05LogArgument / pow2z q11EdgeS001G011082P05LogK)) = N3.frac (1287064119943) 1099511627776 := root129_rdn_cert (1287064119943 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P05LogDown = N3.frac (1287064119943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287064119943 : Int) * 1099511627776 = (1287064119943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082P05LogArgument / pow2z q11EdgeS001G011082P05LogK)) = q11EdgeS001G011082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P05LogUp_exact : rup (q11EdgeS001G011082P05LogArgument / pow2z q11EdgeS001G011082P05LogK) = q11EdgeS001G011082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P05LogArgument = N3.frac (14677968073959356965350007354786702428105929) (6269538680851364833602589838286174006250000) := rfl
  have hInt10 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12539077361702729667205179676572348012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14677968073959356965350007354786702428105929 : Int) * 1 * (12539077361702729667205179676572348012500000 : Int) = (14677968073959356965350007354786702428105929 : Int) * 6269538680851364833602589838286174006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P05LogArgument / pow2z q11EdgeS001G011082P05LogK) = N3.frac (14677968073959356965350007354786702428105929) (12539077361702729667205179676572348012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12539077361702729667205179676572348012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287064119944 : Int)-1) * 12539077361702729667205179676572348012500000 < (14677968073959356965350007354786702428105929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6094083135958367396320662528643944059183903 rfl
  have hInt18 : (14677968073959356965350007354786702428105929 : Int) * 1099511627776 ≤ (1287064119944 : Int) * 12539077361702729667205179676572348012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6444994225744362270884517147928403953316096 rfl
  have hBridge19 : (rup (q11EdgeS001G011082P05LogArgument / pow2z q11EdgeS001G011082P05LogK)) = N3.frac (1287064119944) 1099511627776 := root129_rup_cert (1287064119944 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P05LogUp = N3.frac (160883014993) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287064119944 : Int) * 137438953472 = (160883014993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082P05LogArgument / pow2z q11EdgeS001G011082P05LogK)) = q11EdgeS001G011082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P05LogY_exact : logCoordinate q11EdgeS001G011082P05LogDown = q11EdgeS001G011082P05LogY := by
  have hBridge1 : q11EdgeS001G011082P05LogDown = N3.frac (1287064119943) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1287064119943 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (187552492167 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082P05LogDown - (1 : Rat)) = N3.frac (187552492167) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1287064119943 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2386575747719 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082P05LogDown + (1 : Rat)) = N3.frac (2386575747719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187552492167 : Int) * 1099511627776 * (2386575747719 : Int) = (187552492167 : Int) * 1099511627776 * (2386575747719 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082P05LogDown - (1 : Rat)) / (q11EdgeS001G011082P05LogDown + (1 : Rat))) = N3.frac (187552492167) (2386575747719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082P05LogDown = ((q11EdgeS001G011082P05LogDown - (1 : Rat)) / (q11EdgeS001G011082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082P05LogDown = N3.frac (187552492167) (2386575747719) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt23 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187552492167 : Int) * 2386575747719 = (187552492167 : Int) * 2386575747719 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082P05LogDown = q11EdgeS001G011082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082P05LogH0 : Rat := ((2312647301928629989245493788993692241589927428237170008417078764942016077172836470161492448889589868958718573914496898901129292 : Rat) / 2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385)
def q11EdgeS001G011082P05LogH1 : Rat := ((406701639696404663806585156929997251232833576603231571987521900009274002629328832595895083766512347489 : Rat) / 1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355)
def q11EdgeS001G011082P05LogH2 : Rat := ((14291008062554622766601585559700833468974150465240916520931453992638249622112 : Rat) / 71139706268628880314705104821166830254490127467127537149044710942392985927185)
def q11EdgeS001G011082P05LogH3 : Rat := ((358579265471230356979560332190920756657641643341015 : Rat) / 2497995302162944084630983655476321429858874272899117)
def q11EdgeS001G011082P05LogH4 : Rat := ((62969765231468016637935572 : Rat) / 563878636160449889436593139)
def q11EdgeS001G011082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P05LogP1 : Rat := ((35175937318052596355889 : Rat) / 5695743799600503933702961)
def q11EdgeS001G011082P05LogP2 : Rat := ((1237346566203565285359816134708056802344980321 : Rat) / 32441497430687585514688099421770408179985380167521)
def q11EdgeS001G011082P05LogP3 : Rat := ((43524825253484229626291750249865081039711252504131282992716017460369 : Rat) / 184778457840594494323909363171861896764909421992539057529986262188033729681)
def q11EdgeS001G011082P05LogP4 : Rat := ((1531026524895753969634995962748438366977359895381191025773203312163596557799398305877263041 : Rat) / 1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441)
def q11EdgeS001G011082P05LogP5 : Rat := ((53855293072008934536209209319234037746267687855984336445045427123244919851398308912798228243580048245257702398449 : Rat) / 5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801)
def q11EdgeS001G011082P05LogP6 : Rat := ((1894410413346338533742582326372772126265071905333079984772675411687873483830466992236806631127499309270148817921507648491649272485616161 : Rat) / 34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761)
theorem q11EdgeS001G011082P05LogH6_exact : hsum (q11EdgeS001G011082P05LogY ^ 2) 6 0 = q11EdgeS001G011082P05LogH6 := by
  have hBridge1 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt2 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge6 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge8 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082P05LogH5_exact : hsum (q11EdgeS001G011082P05LogY ^ 2) 5 1 = q11EdgeS001G011082P05LogH5 := by
  have hBridge1 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt2 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge6 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge8 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35175937318052596355889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5695743799600503933702961 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH6)) = q11EdgeS001G011082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 5 0 q11EdgeS001G011082P05LogH6 q11EdgeS001G011082P05LogH5 q11EdgeS001G011082P05LogH6_exact hBridge32
theorem q11EdgeS001G011082P05LogH4_exact : hsum (q11EdgeS001G011082P05LogY ^ 2) 4 2 = q11EdgeS001G011082P05LogH4 := by
  have hBridge1 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt2 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge6 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge8 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P05LogH4 = N3.frac (62969765231468016637935572) (563878636160449889436593139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62653181795605543270732571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35175937318052596355889 : Int) * (1 : Int) * (62653181795605543270732571 : Int) = (35175937318052596355889 : Int) * 5695743799600503933702961 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH5) = N3.frac (35175937318052596355889) (62653181795605543270732571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62653181795605543270732571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563878636160449889436593139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62653181795605543270732571 + (35175937318052596355889 : Int) * 9) * (563878636160449889436593139 : Int) = (62969765231468016637935572 : Int) * 9 * 62653181795605543270732571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH5)) = N3.frac (62969765231468016637935572) (563878636160449889436593139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563878636160449889436593139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563878636160449889436593139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62969765231468016637935572 : Int) * 563878636160449889436593139 = (62969765231468016637935572 : Int) * 563878636160449889436593139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH5)) = q11EdgeS001G011082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 4 1 q11EdgeS001G011082P05LogH5 q11EdgeS001G011082P05LogH4 q11EdgeS001G011082P05LogH5_exact hBridge32
theorem q11EdgeS001G011082P05LogH3_exact : hsum (q11EdgeS001G011082P05LogY ^ 2) 3 3 = q11EdgeS001G011082P05LogH3 := by
  have hBridge1 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt2 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge6 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge8 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P05LogH3 = N3.frac (358579265471230356979560332190920756657641643341015) (2497995302162944084630983655476321429858874272899117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P05LogH4 = N3.frac (62969765231468016637935572) (563878636160449889436593139) := rfl
  have hInt19 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563878636160449889436593139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (356856471737563440661569093639474489979839181842731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35175937318052596355889 : Int) * (62969765231468016637935572 : Int) * (356856471737563440661569093639474489979839181842731 : Int) = (246113390523845188284462650206609525400351642612 : Int) * 5695743799600503933702961 * 563878636160449889436593139 := rfl
  have hBridge23 : ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH4) = N3.frac (246113390523845188284462650206609525400351642612) (356856471737563440661569093639474489979839181842731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356856471737563440661569093639474489979839181842731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2497995302162944084630983655476321429858874272899117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 356856471737563440661569093639474489979839181842731 + (246113390523845188284462650206609525400351642612 : Int) * 7) * (2497995302162944084630983655476321429858874272899117 : Int) = (358579265471230356979560332190920756657641643341015 : Int) * 7 * 356856471737563440661569093639474489979839181842731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH4)) = N3.frac (358579265471230356979560332190920756657641643341015) (2497995302162944084630983655476321429858874272899117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2497995302162944084630983655476321429858874272899117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2497995302162944084630983655476321429858874272899117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358579265471230356979560332190920756657641643341015 : Int) * 2497995302162944084630983655476321429858874272899117 = (358579265471230356979560332190920756657641643341015 : Int) * 2497995302162944084630983655476321429858874272899117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH4)) = q11EdgeS001G011082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 3 2 q11EdgeS001G011082P05LogH4 q11EdgeS001G011082P05LogH3 q11EdgeS001G011082P05LogH4_exact hBridge32
theorem q11EdgeS001G011082P05LogH2_exact : hsum (q11EdgeS001G011082P05LogY ^ 2) 2 4 = q11EdgeS001G011082P05LogH2 := by
  have hBridge1 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt2 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge6 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge8 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P05LogH2 = N3.frac (14291008062554622766601585559700833468974150465240916520931453992638249622112) (71139706268628880314705104821166830254490127467127537149044710942392985927185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P05LogH3 = N3.frac (358579265471230356979560332190920756657641643341015) (2497995302162944084630983655476321429858874272899117) := rfl
  have hInt19 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2497995302162944084630983655476321429858874272899117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14227941253725776062941020964233366050898025493425507429808942188478597185437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35175937318052596355889 : Int) * (358579265471230356979560332190920756657641643341015 : Int) * (14227941253725776062941020964233366050898025493425507429808942188478597185437 : Int) = (12613361765769340732112919093493483615224994363081818224502360831930487335 : Int) * 5695743799600503933702961 * 2497995302162944084630983655476321429858874272899117 := rfl
  have hBridge23 : ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH3) = N3.frac (12613361765769340732112919093493483615224994363081818224502360831930487335) (14227941253725776062941020964233366050898025493425507429808942188478597185437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14227941253725776062941020964233366050898025493425507429808942188478597185437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71139706268628880314705104821166830254490127467127537149044710942392985927185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14227941253725776062941020964233366050898025493425507429808942188478597185437 + (12613361765769340732112919093493483615224994363081818224502360831930487335 : Int) * 5) * (71139706268628880314705104821166830254490127467127537149044710942392985927185 : Int) = (14291008062554622766601585559700833468974150465240916520931453992638249622112 : Int) * 5 * 14227941253725776062941020964233366050898025493425507429808942188478597185437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH3)) = N3.frac (14291008062554622766601585559700833468974150465240916520931453992638249622112) (71139706268628880314705104821166830254490127467127537149044710942392985927185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71139706268628880314705104821166830254490127467127537149044710942392985927185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71139706268628880314705104821166830254490127467127537149044710942392985927185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14291008062554622766601585559700833468974150465240916520931453992638249622112 : Int) * 71139706268628880314705104821166830254490127467127537149044710942392985927185 = (14291008062554622766601585559700833468974150465240916520931453992638249622112 : Int) * 71139706268628880314705104821166830254490127467127537149044710942392985927185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH3)) = q11EdgeS001G011082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 2 3 q11EdgeS001G011082P05LogH3 q11EdgeS001G011082P05LogH2 q11EdgeS001G011082P05LogH3_exact hBridge32
theorem q11EdgeS001G011082P05LogH1_exact : hsum (q11EdgeS001G011082P05LogY ^ 2) 1 5 = q11EdgeS001G011082P05LogH1 := by
  have hBridge1 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt2 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge6 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge8 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P05LogH1 = N3.frac (406701639696404663806585156929997251232833576603231571987521900009274002629328832595895083766512347489) (1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P05LogH2 = N3.frac (14291008062554622766601585559700833468974150465240916520931453992638249622112) (71139706268628880314705104821166830254490127467127537149044710942392985927185) := rfl
  have hInt19 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71139706268628880314705104821166830254490127467127537149044710942392985927185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (405193540884944046741579605503474296881691093834768214675021599888906692571442972805478759898964894785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35175937318052596355889 : Int) * (14291008062554622766601585559700833468974150465240916520931453992638249622112 : Int) * (405193540884944046741579605503474296881691093834768214675021599888906692571442972805478759898964894785 : Int) = (502699603820205688335183808840984783714160922821119104166766706789103352628619930138774622515817568 : Int) * 5695743799600503933702961 * 71139706268628880314705104821166830254490127467127537149044710942392985927185 := rfl
  have hBridge23 : ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH2) = N3.frac (502699603820205688335183808840984783714160922821119104166766706789103352628619930138774622515817568) (405193540884944046741579605503474296881691093834768214675021599888906692571442972805478759898964894785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (405193540884944046741579605503474296881691093834768214675021599888906692571442972805478759898964894785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 405193540884944046741579605503474296881691093834768214675021599888906692571442972805478759898964894785 + (502699603820205688335183808840984783714160922821119104166766706789103352628619930138774622515817568 : Int) * 3) * (1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355 : Int) = (406701639696404663806585156929997251232833576603231571987521900009274002629328832595895083766512347489 : Int) * 3 * 405193540884944046741579605503474296881691093834768214675021599888906692571442972805478759898964894785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH2)) = N3.frac (406701639696404663806585156929997251232833576603231571987521900009274002629328832595895083766512347489) (1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (406701639696404663806585156929997251232833576603231571987521900009274002629328832595895083766512347489 : Int) * 1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355 = (406701639696404663806585156929997251232833576603231571987521900009274002629328832595895083766512347489 : Int) * 1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH2)) = q11EdgeS001G011082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 1 4 q11EdgeS001G011082P05LogH2 q11EdgeS001G011082P05LogH1 q11EdgeS001G011082P05LogH2_exact hBridge32
theorem q11EdgeS001G011082P05LogH0_exact : hsum (q11EdgeS001G011082P05LogY ^ 2) 0 6 = q11EdgeS001G011082P05LogH0 := by
  have hBridge1 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt2 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge6 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge8 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P05LogH0 = N3.frac (2312647301928629989245493788993692241589927428237170008417078764942016077172836470161492448889589868958718573914496898901129292) (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P05LogH1 = N3.frac (406701639696404663806585156929997251232833576603231571987521900009274002629328832595895083766512347489) (1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355) := rfl
  have hInt19 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35175937318052596355889 : Int) * (406701639696404663806585156929997251232833576603231571987521900009274002629328832595895083766512347489 : Int) * (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 : Int) = (4768703795036647342735138235136702391218042388068886330422869114795407520032102483882042797234540094764129214836948093170907 : Int) * 5695743799600503933702961 * 1215580622654832140224738816510422890645073281504304644025064799666720077714328918416436279696894684355 := rfl
  have hBridge23 : ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH1) = N3.frac (4768703795036647342735138235136702391218042388068886330422869114795407520032102483882042797234540094764129214836948093170907) (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 + (4768703795036647342735138235136702391218042388068886330422869114795407520032102483882042797234540094764129214836948093170907 : Int) * 1) * (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 : Int) = (2312647301928629989245493788993692241589927428237170008417078764942016077172836470161492448889589868958718573914496898901129292 : Int) * 1 * 2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH1)) = N3.frac (2312647301928629989245493788993692241589927428237170008417078764942016077172836470161492448889589868958718573914496898901129292) (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2312647301928629989245493788993692241589927428237170008417078764942016077172836470161492448889589868958718573914496898901129292 : Int) * 2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 = (2312647301928629989245493788993692241589927428237170008417078764942016077172836470161492448889589868958718573914496898901129292 : Int) * 2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P05LogY ^ 2) * q11EdgeS001G011082P05LogH1)) = q11EdgeS001G011082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 0 5 q11EdgeS001G011082P05LogH1 q11EdgeS001G011082P05LogH0 q11EdgeS001G011082P05LogH1_exact hBridge32
theorem q11EdgeS001G011082P05LogP0_exact : (q11EdgeS001G011082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P05LogP0 := by
  have hBridge1 : q11EdgeS001G011082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082P05LogP1_exact : (q11EdgeS001G011082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P05LogP1 := by
  have hBridge1 : q11EdgeS001G011082P05LogP1 = N3.frac (35175937318052596355889) (5695743799600503933702961) := rfl
  have hBridge2 : q11EdgeS001G011082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt4 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge8 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge10 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35175937318052596355889 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 1 * 5695743799600503933702961 := rfl
  have hBridge15 : (q11EdgeS001G011082P05LogP0 * (q11EdgeS001G011082P05LogY ^ 2)) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35175937318052596355889 : Int) * 5695743799600503933702961 = (35175937318052596355889 : Int) * 5695743799600503933702961 := rfl
  have hBridge19 : (q11EdgeS001G011082P05LogP0 * (q11EdgeS001G011082P05LogY ^ 2)) = q11EdgeS001G011082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 0 q11EdgeS001G011082P05LogP0 q11EdgeS001G011082P05LogP1 q11EdgeS001G011082P05LogP0_exact hBridge19
theorem q11EdgeS001G011082P05LogP2_exact : (q11EdgeS001G011082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P05LogP2 := by
  have hBridge1 : q11EdgeS001G011082P05LogP2 = N3.frac (1237346566203565285359816134708056802344980321) (32441497430687585514688099421770408179985380167521) := rfl
  have hBridge2 : q11EdgeS001G011082P05LogP1 = N3.frac (35175937318052596355889) (5695743799600503933702961) := rfl
  have hBridge3 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt4 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge8 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge10 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge9.trans hBridge8
  have hInt11 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32441497430687585514688099421770408179985380167521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35175937318052596355889 : Int) * (35175937318052596355889 : Int) * (32441497430687585514688099421770408179985380167521 : Int) = (1237346566203565285359816134708056802344980321 : Int) * 5695743799600503933702961 * 5695743799600503933702961 := rfl
  have hBridge15 : (q11EdgeS001G011082P05LogP1 * (q11EdgeS001G011082P05LogY ^ 2)) = N3.frac (1237346566203565285359816134708056802344980321) (32441497430687585514688099421770408179985380167521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32441497430687585514688099421770408179985380167521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32441497430687585514688099421770408179985380167521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1237346566203565285359816134708056802344980321 : Int) * 32441497430687585514688099421770408179985380167521 = (1237346566203565285359816134708056802344980321 : Int) * 32441497430687585514688099421770408179985380167521 := rfl
  have hBridge19 : (q11EdgeS001G011082P05LogP1 * (q11EdgeS001G011082P05LogY ^ 2)) = q11EdgeS001G011082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 1 q11EdgeS001G011082P05LogP1 q11EdgeS001G011082P05LogP2 q11EdgeS001G011082P05LogP1_exact hBridge19
theorem q11EdgeS001G011082P05LogP3_exact : (q11EdgeS001G011082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P05LogP3 := by
  have hBridge1 : q11EdgeS001G011082P05LogP3 = N3.frac (43524825253484229626291750249865081039711252504131282992716017460369) (184778457840594494323909363171861896764909421992539057529986262188033729681) := rfl
  have hBridge2 : q11EdgeS001G011082P05LogP2 = N3.frac (1237346566203565285359816134708056802344980321) (32441497430687585514688099421770408179985380167521) := rfl
  have hBridge3 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt4 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge8 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge10 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge9.trans hBridge8
  have hInt11 : (32441497430687585514688099421770408179985380167521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184778457840594494323909363171861896764909421992539057529986262188033729681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1237346566203565285359816134708056802344980321 : Int) * (35175937318052596355889 : Int) * (184778457840594494323909363171861896764909421992539057529986262188033729681 : Int) = (43524825253484229626291750249865081039711252504131282992716017460369 : Int) * 32441497430687585514688099421770408179985380167521 * 5695743799600503933702961 := rfl
  have hBridge15 : (q11EdgeS001G011082P05LogP2 * (q11EdgeS001G011082P05LogY ^ 2)) = N3.frac (43524825253484229626291750249865081039711252504131282992716017460369) (184778457840594494323909363171861896764909421992539057529986262188033729681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184778457840594494323909363171861896764909421992539057529986262188033729681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184778457840594494323909363171861896764909421992539057529986262188033729681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43524825253484229626291750249865081039711252504131282992716017460369 : Int) * 184778457840594494323909363171861896764909421992539057529986262188033729681 = (43524825253484229626291750249865081039711252504131282992716017460369 : Int) * 184778457840594494323909363171861896764909421992539057529986262188033729681 := rfl
  have hBridge19 : (q11EdgeS001G011082P05LogP2 * (q11EdgeS001G011082P05LogY ^ 2)) = q11EdgeS001G011082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 2 q11EdgeS001G011082P05LogP2 q11EdgeS001G011082P05LogP3 q11EdgeS001G011082P05LogP2_exact hBridge19
theorem q11EdgeS001G011082P05LogP4_exact : (q11EdgeS001G011082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P05LogP4 := by
  have hBridge1 : q11EdgeS001G011082P05LogP4 = N3.frac (1531026524895753969634995962748438366977359895381191025773203312163596557799398305877263041) (1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441) := rfl
  have hBridge2 : q11EdgeS001G011082P05LogP3 = N3.frac (43524825253484229626291750249865081039711252504131282992716017460369) (184778457840594494323909363171861896764909421992539057529986262188033729681) := rfl
  have hBridge3 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt4 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge8 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge10 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge9.trans hBridge8
  have hInt11 : (184778457840594494323909363171861896764909421992539057529986262188033729681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43524825253484229626291750249865081039711252504131282992716017460369 : Int) * (35175937318052596355889 : Int) * (1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441 : Int) = (1531026524895753969634995962748438366977359895381191025773203312163596557799398305877263041 : Int) * 184778457840594494323909363171861896764909421992539057529986262188033729681 * 5695743799600503933702961 := rfl
  have hBridge15 : (q11EdgeS001G011082P05LogP3 * (q11EdgeS001G011082P05LogY ^ 2)) = N3.frac (1531026524895753969634995962748438366977359895381191025773203312163596557799398305877263041) (1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1531026524895753969634995962748438366977359895381191025773203312163596557799398305877263041 : Int) * 1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441 = (1531026524895753969634995962748438366977359895381191025773203312163596557799398305877263041 : Int) * 1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441 := rfl
  have hBridge19 : (q11EdgeS001G011082P05LogP3 * (q11EdgeS001G011082P05LogY ^ 2)) = q11EdgeS001G011082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 3 q11EdgeS001G011082P05LogP3 q11EdgeS001G011082P05LogP4 q11EdgeS001G011082P05LogP3_exact hBridge19
theorem q11EdgeS001G011082P05LogP5_exact : (q11EdgeS001G011082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P05LogP5 := by
  have hBridge1 : q11EdgeS001G011082P05LogP5 = N3.frac (53855293072008934536209209319234037746267687855984336445045427123244919851398308912798228243580048245257702398449) (5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801) := rfl
  have hBridge2 : q11EdgeS001G011082P05LogP4 = N3.frac (1531026524895753969634995962748438366977359895381191025773203312163596557799398305877263041) (1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441) := rfl
  have hBridge3 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt4 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge8 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge10 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge9.trans hBridge8
  have hInt11 : (1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1531026524895753969634995962748438366977359895381191025773203312163596557799398305877263041 : Int) * (35175937318052596355889 : Int) * (5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801 : Int) = (53855293072008934536209209319234037746267687855984336445045427123244919851398308912798228243580048245257702398449 : Int) * 1052450755545309212315791183125907264627769074895501856298757402308848552133618111183061714023285441 * 5695743799600503933702961 := rfl
  have hBridge15 : (q11EdgeS001G011082P05LogP4 * (q11EdgeS001G011082P05LogY ^ 2)) = N3.frac (53855293072008934536209209319234037746267687855984336445045427123244919851398308912798228243580048245257702398449) (5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53855293072008934536209209319234037746267687855984336445045427123244919851398308912798228243580048245257702398449 : Int) * 5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801 = (53855293072008934536209209319234037746267687855984336445045427123244919851398308912798228243580048245257702398449 : Int) * 5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801 := rfl
  have hBridge19 : (q11EdgeS001G011082P05LogP4 * (q11EdgeS001G011082P05LogY ^ 2)) = q11EdgeS001G011082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 4 q11EdgeS001G011082P05LogP4 q11EdgeS001G011082P05LogP5 q11EdgeS001G011082P05LogP4_exact hBridge19
theorem q11EdgeS001G011082P05LogP6_exact : (q11EdgeS001G011082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P05LogP6 := by
  have hBridge1 : q11EdgeS001G011082P05LogP6 = N3.frac (1894410413346338533742582326372772126265071905333079984772675411687873483830466992236806631127499309270148817921507648491649272485616161) (34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761) := rfl
  have hBridge2 : q11EdgeS001G011082P05LogP5 = N3.frac (53855293072008934536209209319234037746267687855984336445045427123244919851398308912798228243580048245257702398449) (5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801) := rfl
  have hBridge3 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hInt4 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge8 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge10 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge9.trans hBridge8
  have hInt11 : (5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53855293072008934536209209319234037746267687855984336445045427123244919851398308912798228243580048245257702398449 : Int) * (35175937318052596355889 : Int) * (34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761 : Int) = (1894410413346338533742582326372772126265071905333079984772675411687873483830466992236806631127499309270148817921507648491649272485616161 : Int) * 5994489865282060628318853638333910491425219184023639278147158170979793947150141214747040015824299555490790765453662209890801 * 5695743799600503933702961 := rfl
  have hBridge15 : (q11EdgeS001G011082P05LogP5 * (q11EdgeS001G011082P05LogY ^ 2)) = N3.frac (1894410413346338533742582326372772126265071905333079984772675411687873483830466992236806631127499309270148817921507648491649272485616161) (34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1894410413346338533742582326372772126265071905333079984772675411687873483830466992236806631127499309270148817921507648491649272485616161 : Int) * 34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761 = (1894410413346338533742582326372772126265071905333079984772675411687873483830466992236806631127499309270148817921507648491649272485616161 : Int) * 34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761 := rfl
  have hBridge19 : (q11EdgeS001G011082P05LogP5 * (q11EdgeS001G011082P05LogY ^ 2)) = q11EdgeS001G011082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05LogY ^ 2) 5 q11EdgeS001G011082P05LogP5 q11EdgeS001G011082P05LogP6 q11EdgeS001G011082P05LogP5_exact hBridge19
def q11EdgeS001G011082P05LogPositive : QI := ⟨((233823468419 : Rat) / 274877906944), ((467646936839 : Rat) / 549755813888)⟩
theorem q11EdgeS001G011082P05LogPositive_exact : logPos q11EdgeS001G011082P05LogArgument q11EdgeS001G011082P05LogK = q11EdgeS001G011082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082P05LogArgument q11EdgeS001G011082P05LogK q11EdgeS001G011082P05LogDown q11EdgeS001G011082P05LogUp q11EdgeS001G011082P05LogY q11EdgeS001G011082P05LogH0 q11EdgeS001G011082P05LogP6 q11EdgeS001G011082P05LogPositive
    q11EdgeS001G011082P05LogDown_exact q11EdgeS001G011082P05LogUp_exact q11EdgeS001G011082P05LogY_exact q11EdgeS001G011082P05LogH0_exact q11EdgeS001G011082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P05LogDown = N3.frac (1287064119943) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P05LogUp = N3.frac (160883014993) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G011082P05LogY = N3.frac (187552492167) (2386575747719) := rfl
  have hBridge7 : q11EdgeS001G011082P05LogH0 = N3.frac (2312647301928629989245493788993692241589927428237170008417078764942016077172836470161492448889589868958718573914496898901129292) (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385) := rfl
  have hBridge8 : q11EdgeS001G011082P05LogP6 = N3.frac (1894410413346338533742582326372772126265071905333079984772675411687873483830466992236806631127499309270148817921507648491649272485616161) (34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1287064119943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287064119942 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2386575747719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2386575747718 rfl
  have hInt15 : (0 : Int) * 2386575747719 ≤ (187552492167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187552492167 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G011082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187552492167 : Int) * (2312647301928629989245493788993692241589927428237170008417078764942016077172836470161492448889589868958718573914496898901129292 : Int) * (5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815 : Int) = (433742764980003060051006768100286614953203535610550282621891489130809504523146479575135241745394451745722621780456090158899842445284255764 : Int) * 2386575747719 * 2307878598133593341902758650758555539198709385849101122086655895827220669652804367677610406092355328863954444699659950807958385 := rfl
  have hBridge21 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0) = N3.frac (433742764980003060051006768100286614953203535610550282621891489130809504523146479575135241745394451745722621780456090158899842445284255764) (5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (433742764980003060051006768100286614953203535610550282621891489130809504523146479575135241745394451745722621780456090158899842445284255764 : Int) * (5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815 : Int) = (867485529960006120102013536200573229906407071221100565243782978261619009046292959150270483490788903491445243560912180317799684890568511528 : Int) * 1 * 5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0)) = N3.frac (867485529960006120102013536200573229906407071221100565243782978261619009046292959150270483490788903491445243560912180317799684890568511528) (5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81485043057484399442232140370360403920178865873459407431073298969393655121753947308361550100869771149695411466276555516157247116809543163936822809879255290573159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187552492167 : Int) * (1894410413346338533742582326372772126265071905333079984772675411687873483830466992236806631127499309270148817921507648491649272485616161 : Int) * (81485043057484399442232140370360403920178865873459407431073298969393655121753947308361550100869771149695411466276555516157247116809543163936822809879255290573159 : Int) = (355301394210222390107885936961381981733405833490674249370061684426223391825000661717445725493633972580187496660147872464560639542769773656121110887 : Int) * 2386575747719 * 34143078481948356954333564557167424782170757329446134236275522016151434053830207729693161397579721614775796020545396993588532716459968341747380361761 := rfl
  have hBridge31 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) = N3.frac (355301394210222390107885936961381981733405833490674249370061684426223391825000661717445725493633972580187496660147872464560639542769773656121110887) (81485043057484399442232140370360403920178865873459407431073298969393655121753947308361550100869771149695411466276555516157247116809543163936822809879255290573159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2386575747719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (187552492167 : Int) * (187552492167 : Int) * (5695743799600503933702961 : Int) = (35175937318052596355889 : Int) * 2386575747719 * 2386575747719 := rfl
  have hBridge36 : (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) = N3.frac (35175937318052596355889) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G011082P05LogY ^ 2) = (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogY) := pow_two q11EdgeS001G011082P05LogY
  have hBridge38 : (q11EdgeS001G011082P05LogY ^ 2) = N3.frac (35175937318052596355889) (5695743799600503933702961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5695743799600503933702961 - (35175937318052596355889 : Int) * 1) * (5695743799600503933702961 : Int) = (5660567862282451337347072 : Int) * 1 * 5695743799600503933702961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2)) = N3.frac (5660567862282451337347072) (5695743799600503933702961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81485043057484399442232140370360403920178865873459407431073298969393655121753947308361550100869771149695411466276555516157247116809543163936822809879255290573159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5695743799600503933702961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80981805400069062469663767837705878102158483118268301492115349524429881846840913594421044084338703351672974755272206646799442102081183117137996596478211593863168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5660567862282451337347072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (355301394210222390107885936961381981733405833490674249370061684426223391825000661717445725493633972580187496660147872464560639542769773656121110887 : Int) * 5695743799600503933702961 * (80981805400069062469663767837705878102158483118268301492115349524429881846840913594421044084338703351672974755272206646799442102081183117137996596478211593863168 : Int) = (355301394210222390107885936961381981733405833490674249370061684426223391825000661717445725493633972580187496660147872464560639542769773656121110887 : Int) * 81485043057484399442232140370360403920178865873459407431073298969393655121753947308361550100869771149695411466276555516157247116809543163936822809879255290573159 * (5660567862282451337347072 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2))) = N3.frac (355301394210222390107885936961381981733405833490674249370061684426223391825000661717445725493633972580187496660147872464560639542769773656121110887) (80981805400069062469663767837705878102158483118268301492115349524429881846840913594421044084338703351672974755272206646799442102081183117137996596478211593863168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80981805400069062469663767837705878102158483118268301492115349524429881846840913594421044084338703351672974755272206646799442102081183117137996596478211593863168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40490902700034531234831883918852939051079241559134150746057674762214940923420456797210522042169351675836487377636103323399721051040591558568998298239105796931584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (355301394210222390107885936961381981733405833490674249370061684426223391825000661717445725493633972580187496660147872464560639542769773656121110887 : Int) * (40490902700034531234831883918852939051079241559134150746057674762214940923420456797210522042169351675836487377636103323399721051040591558568998298239105796931584 : Int) = (355301394210222390107885936961381981733405833490674249370061684426223391825000661717445725493633972580187496660147872464560639542769773656121110887 : Int) * 1 * 80981805400069062469663767837705878102158483118268301492115349524429881846840913594421044084338703351672974755272206646799442102081183117137996596478211593863168 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2)))) = N3.frac (355301394210222390107885936961381981733405833490674249370061684426223391825000661717445725493633972580187496660147872464560639542769773656121110887) (40490902700034531234831883918852939051079241559134150746057674762214940923420456797210522042169351675836487377636103323399721051040591558568998298239105796931584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G011082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G011082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G011082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G011082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((160883014993 : Int) * 1099511627776 - (1287064119943 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G011082P05LogUp - q11EdgeS001G011082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287064119943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1287064119943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1287064119943 : Int) = (1 : Int) * 1099511627776 * (1287064119943 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G011082P05LogUp - q11EdgeS001G011082P05LogDown) / q11EdgeS001G011082P05LogDown) = N3.frac (1) (1287064119943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40490902700034531234831883918852939051079241559134150746057674762214940923420456797210522042169351675836487377636103323399721051040591558568998298239105796931584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((867485529960006120102013536200573229906407071221100565243782978261619009046292959150270483490788903491445243560912180317799684890568511528 : Int) * 40490902700034531234831883918852939051079241559134150746057674762214940923420456797210522042169351675836487377636103323399721051040591558568998298239105796931584 - (355301394210222390107885936961381981733405833490674249370061684426223391825000661717445725493633972580187496660147872464560639542769773656121110887 : Int) * 5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815) * (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 : Int) = (350747193706171261054690381162202205915877194436246474827138206797554449409060819536582275061359577058076919264058067596965049916214422122493180529700549579547359 : Int) * 5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815 * 40490902700034531234831883918852939051079241559134150746057674762214940923420456797210522042169351675836487377636103323399721051040591558568998298239105796931584 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2))))) = N3.frac (350747193706171261054690381162202205915877194436246474827138206797554449409060819536582275061359577058076919264058067596965049916214422122493180529700549579547359) (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G011082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((350747193706171261054690381162202205915877194436246474827138206797554449409060819536582275061359577058076919264058067596965049916214422122493180529700549579547359 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120) * (212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000 : Int) = (180662700764966195664324443381729475841011001494631206616766825432492524266394840371834416221152070538897444102913054432337327981794431016756124287256094399350033229207570978479 : Int) * 2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2))))) + ((q11EdgeS001G011082P05LogK : Rat) * L2.lo)) = N3.frac (180662700764966195664324443381729475841011001494631206616766825432492524266394840371834416221152070538897444102913054432337327981794431016756124287256094399350033229207570978479) (212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40490902700034531234831883918852939051079241559134150746057674762214940923420456797210522042169351675836487377636103323399721051040591558568998298239105796931584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((867485529960006120102013536200573229906407071221100565243782978261619009046292959150270483490788903491445243560912180317799684890568511528 : Int) * 40490902700034531234831883918852939051079241559134150746057674762214940923420456797210522042169351675836487377636103323399721051040591558568998298239105796931584 + (355301394210222390107885936961381981733405833490674249370061684426223391825000661717445725493633972580187496660147872464560639542769773656121110887 : Int) * 5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815) * (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 : Int) = (350747193706210344208053505625114073368942946454237149468822180964985156194347704109683025134148496087881219001041888221597666182185523792842885204802722901744929 : Int) * 5507927090985358047803856241122895272499549066652601788148002700096108941710253475915422050455038151953326221686244383484542040857210673815 * 40490902700034531234831883918852939051079241559134150746057674762214940923420456797210522042169351675836487377636103323399721051040591558568998298239105796931584 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2))))) = N3.frac (350747193706210344208053505625114073368942946454237149468822180964985156194347704109683025134148496087881219001041888221597666182185523792842885204802722901744929) (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287064119943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((350747193706210344208053505625114073368942946454237149468822180964985156194347704109683025134148496087881219001041888221597666182185523792842885204802722901744929 : Int) * 1287064119943 + (1 : Int) * 2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120) * (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 : Int) = (350747193707940638459905174048806358968270641120273707835251090596868624409543680079438359277192304005137751172457426663878748008937874190064832863760806453140769 : Int) * 2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 * 1287064119943 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2))))) + ((q11EdgeS001G011082P05LogUp - q11EdgeS001G011082P05LogDown) / q11EdgeS001G011082P05LogDown)) = N3.frac (350747193707940638459905174048806358968270641120273707835251090596868624409543680079438359277192304005137751172457426663878748008937874190064832863760806453140769) (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G011082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((350747193707940638459905174048806358968270641120273707835251090596868624409543680079438359277192304005137751172457426663878748008937874190064832863760806453140769 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120) * (212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000 : Int) = (180662700765134936643275114819479915701384422238531900954222788766105591253577079203810153408215368961797397050598169617987648502051755020963605384655566579651194509496567753041 : Int) * 2226999648501899217915753615536911647809358285752378291033172111921821750788125123846578712319314342171006805769985682786984657807232535721294906403150818831237120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2))))) + ((q11EdgeS001G011082P05LogUp - q11EdgeS001G011082P05LogDown) / q11EdgeS001G011082P05LogDown)) + ((q11EdgeS001G011082P05LogK : Rat) * L2.hi)) = N3.frac (180662700765134936643275114819479915701384422238531900954222788766105591253577079203810153408215368961797397050598169617987648502051755020963605384655566579651194509496567753041) (212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935293873676 : Int) * 212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000 ≤ (180662700764966195664324443381729475841011001494631206616766825432492524266394840371834416221152070538897444102913054432337327981794431016756124287256094399350033229207570978479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36447022386391810144368736932677958877716543838065994466230239729529581660458711458129408653969861028793444114851636589279825141771275879101937898853177333706073130502354632704 rfl
  have hInt114 : (180662700764966195664324443381729475841011001494631206616766825432492524266394840371834416221152070538897444102913054432337327981794431016756124287256094399350033229207570978479 : Int) * 1099511627776 < ((935293873676 : Int)+1) * 212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175936214355808966710695046287318650601172758010572377099891063058424915752044066008318298743425687045071188088249109831292899945130630680012032514655315978293926869497645367295 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2))))) + ((q11EdgeS001G011082P05LogK : Rat) * L2.lo))) = N3.frac (935293873676) 1099511627776 := root129_rdn_cert (935293873676 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935293873678 : Int)-1) * 212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000 < (180662700765134936643275114819479915701384422238531900954222788766105591253577079203810153408215368961797397050598169617987648502051755020963605384655566579651194509496567753041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9596454082759538218441340251855350730404496662259714559183555362046629949595686677224359366955212857999180772191242532972598306875183558432424971502285215365100431180684066815 rfl
  have hInt118 : (180662700765134936643275114819479915701384422238531900954222788766105591253577079203810153408215368961797397050598169617987648502051755020963605384655566579651194509496567753041 : Int) * 1099511627776 ≤ (935293873678 : Int) * 212383236742200776855063783219996609478889301848638371566121302787954497412502777466447707397395548073864632203100746420572725086901906559113970413508493312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202786782659441238636622442968141258748484805186378657006937747425907867462907090789223348030440335215865451430909503887600126780026723000681545442006208096634899568819315933184 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2))))) + ((q11EdgeS001G011082P05LogUp - q11EdgeS001G011082P05LogDown) / q11EdgeS001G011082P05LogDown)) + ((q11EdgeS001G011082P05LogK : Rat) * L2.hi))) = N3.frac (935293873678) 1099511627776 := root129_rup_cert (935293873678 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G011082P05LogPositive.lo = N3.frac (233823468419) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G011082P05LogPositive.hi = N3.frac (467646936839) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935293873676 : Int) * 274877906944 = (233823468419 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2))))) + ((q11EdgeS001G011082P05LogK : Rat) * L2.lo))) = q11EdgeS001G011082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935293873678 : Int) * 549755813888 = (467646936839 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G011082P05LogY * q11EdgeS001G011082P05LogP6) / ((1 : Rat) - (q11EdgeS001G011082P05LogY ^ 2))))) + ((q11EdgeS001G011082P05LogUp - q11EdgeS001G011082P05LogDown) / q11EdgeS001G011082P05LogDown)) + ((q11EdgeS001G011082P05LogK : Rat) * L2.hi))) = q11EdgeS001G011082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G011082P05LogValue : QI := ⟨((233823468419 : Rat) / 274877906944), ((467646936839 : Rat) / 549755813888)⟩
theorem q11EdgeS001G011082P05LogValue_exact : logI q11EdgeS001G011082P05LogArgument = q11EdgeS001G011082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082P05LogArgument q11EdgeS001G011082P05LogK q11EdgeS001G011082P05LogPositive q11EdgeS001G011082P05LogValue q11EdgeS001G011082P05LogK_exact q11EdgeS001G011082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P05LogArgument = N3.frac (14677968073959356965350007354786702428105929) (6269538680851364833602589838286174006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6269538680851364833602589838286174006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6269538680851364833602589838286174006249999 rfl
  have hInt7 : (0 : Int) * 6269538680851364833602589838286174006250000 < (14677968073959356965350007354786702428105929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14677968073959356965350007354786702428105928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P05LogPositive.lo = N3.frac (233823468419) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G011082P05LogPositive.hi = N3.frac (467646936839) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G011082P05LogValue.lo = N3.frac (233823468419) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G011082P05LogValue.hi = N3.frac (467646936839) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (233823468419 : Int) * 274877906944 = (233823468419 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G011082P05LogPositive.lo = q11EdgeS001G011082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (467646936839 : Int) * 549755813888 = (467646936839 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G011082P05LogPositive.hi = q11EdgeS001G011082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082P05AtanMagnitude : Rat := ((3824496915036882650077 : Rat) / 226255211725000000000)
def q11EdgeS001G011082P05AtanReduced : Rat := ((226255211725000000000 : Rat) / 3824496915036882650077)
def q11EdgeS001G011082P05AtanRatio : Rat := ((226255211725000000000 : Rat) / 3824496915036882650077)
def q11EdgeS001G011082P05AtanDown : Rat := ((65046525507 : Rat) / 1099511627776)
def q11EdgeS001G011082P05AtanUp : Rat := ((16261631377 : Rat) / 274877906944)
def q11EdgeS001G011082P05AtanIndex : Nat := 0
theorem q11EdgeS001G011082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082P05AtanArgument = q11EdgeS001G011082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082P05AtanArgument = N3.frac (3824496915036882650077) (226255211725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (226255211725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226255211724999999999 rfl
  have hInt5 : (0 : Int) * 226255211725000000000 ≤ (3824496915036882650077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824496915036882650077 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082P05AtanMagnitude = N3.frac (3824496915036882650077) (226255211725000000000) := rfl
  have hInt8 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3824496915036882650077 : Int) * 226255211725000000000 = (3824496915036882650077 : Int) * 226255211725000000000 := rfl
  have hBridge11 : q11EdgeS001G011082P05AtanArgument = q11EdgeS001G011082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082P05AtanMagnitude = q11EdgeS001G011082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G011082P05AtanMagnitude = N3.frac (3824496915036882650077) (226255211725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (226255211725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226255211724999999999 rfl
  have hInt5 : (1 : Int) * 226255211725000000000 < (3824496915036882650077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3598241703311882650076 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (226255211725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 226255211725000000000 * (3824496915036882650077 : Int) = (226255211725000000000 : Int) * 1 * (3824496915036882650077 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082P05AtanMagnitude) = N3.frac (226255211725000000000) (3824496915036882650077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082P05AtanReduced = N3.frac (226255211725000000000) (3824496915036882650077) := rfl
  have hInt14 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (226255211725000000000 : Int) * 3824496915036882650077 = (226255211725000000000 : Int) * 3824496915036882650077 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082P05AtanMagnitude) = q11EdgeS001G011082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082P05AtanIndex_exact : atIdx q11EdgeS001G011082P05AtanReduced = q11EdgeS001G011082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G011082P05AtanReduced = N3.frac (226255211725000000000) (3824496915036882650077) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3824496915036882650077 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3824496915036882650076 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (226255211725000000000 : Int) * 8 < (1 : Int) * 3824496915036882650077 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2014455221236882650076 rfl
  have hBridge13 : q11EdgeS001G011082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082P05AtanIndex]
theorem q11EdgeS001G011082P05AtanRatio_exact : (q11EdgeS001G011082P05AtanReduced - (q11EdgeS001G011082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082P05AtanReduced * ((q11EdgeS001G011082P05AtanIndex : Rat) / 4)) = q11EdgeS001G011082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G011082P05AtanReduced = N3.frac (226255211725000000000) (3824496915036882650077) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((226255211725000000000 : Int) * 1 - (0 : Int) * 3824496915036882650077) * (3824496915036882650077 : Int) = (226255211725000000000 : Int) * 3824496915036882650077 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082P05AtanReduced - ((q11EdgeS001G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (226255211725000000000) (3824496915036882650077) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226255211725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3824496915036882650077 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082P05AtanReduced * ((q11EdgeS001G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082P05AtanReduced * ((q11EdgeS001G011082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (226255211725000000000 : Int) * 1 * (3824496915036882650077 : Int) = (226255211725000000000 : Int) * 3824496915036882650077 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P05AtanReduced - ((q11EdgeS001G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P05AtanReduced * ((q11EdgeS001G011082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (226255211725000000000) (3824496915036882650077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082P05AtanRatio = N3.frac (226255211725000000000) (3824496915036882650077) := rfl
  have hInt35 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3824496915036882650077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (226255211725000000000 : Int) * 3824496915036882650077 = (226255211725000000000 : Int) * 3824496915036882650077 := rfl
  have hBridge38 : ((q11EdgeS001G011082P05AtanReduced - ((q11EdgeS001G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P05AtanReduced * ((q11EdgeS001G011082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082P05AtanDown_exact : rdn q11EdgeS001G011082P05AtanRatio = q11EdgeS001G011082P05AtanDown := by
  have hBridge1 : q11EdgeS001G011082P05AtanRatio = N3.frac (226255211725000000000) (3824496915036882650077) := rfl
  have hInt2 : 0 < (3824496915036882650077 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65046525507 : Int) * 3824496915036882650077 ≤ (226255211725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1168871729600663985961 rfl
  have hInt4 : (226255211725000000000 : Int) * 1099511627776 < ((65046525507 : Int)+1) * 3824496915036882650077 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2655625185436218664115 rfl
  have hBridge5 : (rdn q11EdgeS001G011082P05AtanRatio) = N3.frac (65046525507) 1099511627776 := root129_rdn_cert (65046525507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65046525507 : Int) * 1099511627776 = (65046525507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082P05AtanRatio) = q11EdgeS001G011082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082P05AtanUp_exact : rup q11EdgeS001G011082P05AtanRatio = q11EdgeS001G011082P05AtanUp := by
  have hBridge1 : q11EdgeS001G011082P05AtanRatio = N3.frac (226255211725000000000) (3824496915036882650077) := rfl
  have hInt2 : 0 < (3824496915036882650077 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65046525508 : Int)-1) * 3824496915036882650077 < (226255211725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1168871729600663985960 rfl
  have hInt4 : (226255211725000000000 : Int) * 1099511627776 ≤ (65046525508 : Int) * 3824496915036882650077 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2655625185436218664116 rfl
  have hBridge5 : (rup q11EdgeS001G011082P05AtanRatio) = N3.frac (65046525508) 1099511627776 := root129_rup_cert (65046525508 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P05AtanUp = N3.frac (16261631377) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65046525508 : Int) * 274877906944 = (16261631377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082P05AtanRatio) = q11EdgeS001G011082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082P05AtanH0 : Rat := ((993008823961696678928386786173265955130152596550669741524988408942133227590502310799978731786848130169858888798943306740837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G011082P05AtanH1 : Rat := ((820632446070969586106928396254321131917794205695133012048748385784074984156144509018922097677654281 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G011082P05AtanH2 : Rat := ((135708044334487135278540847917872452816472090156472056807080862361032774357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G011082P05AtanH3 : Rat := ((16032881432591481366986931630609239136533272450871 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G011082P05AtanH4 : Rat := ((13260104561436125707304495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G011082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P05AtanP1 : Rat := ((4231050480532801607049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G011082P05AtanP2 : Rat := ((17901788168816851390782763219513997006488401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G011082P05AtanP3 : Rat := ((75743369434068961614456471225612309350427218927288875332978338649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G011082P05AtanP4 : Rat := ((320474019641190997349725675917506251190697437918314432615429422228524675339693347536801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G011082P05AtanP5 : Rat := ((1355941754801139669790514902703374204511546054425961545590445151212913413644449211097728284260942038468510249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G011082P05AtanP6 : Rat := ((5737058013225852250437087906011356262955736749839634445805722371130734937144315462301715607603165132361740165275033759448127145201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G011082P05AtanH6_exact : hsum (-q11EdgeS001G011082P05AtanDown ^ 2) 6 0 = q11EdgeS001G011082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge8 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (-4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082P05AtanH5_exact : hsum (-q11EdgeS001G011082P05AtanDown ^ 2) 5 1 = q11EdgeS001G011082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge8 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (-4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4231050480532801607049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH6)) = q11EdgeS001G011082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P05AtanDown ^ 2) 5 0 q11EdgeS001G011082P05AtanH6 q11EdgeS001G011082P05AtanH5 q11EdgeS001G011082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_22b397c167de1478 : q11EdgeS001G011082P05AtanH4 = N3.frac (13260104561436125707304495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanH4_exact : hsum (-q11EdgeS001G011082P05AtanDown ^ 2) 4 2 = q11EdgeS001G011082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge8 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (-4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P05AtanH4 = N3.frac (13260104561436125707304495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22b397c167de1478
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4231050480532801607049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4231050480532801607049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH5) = N3.frac (-4231050480532801607049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4231050480532801607049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260104561436125707304495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH5)) = N3.frac (13260104561436125707304495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13260104561436125707304495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260104561436125707304495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH5)) = q11EdgeS001G011082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P05AtanDown ^ 2) 4 1 q11EdgeS001G011082P05AtanH5 q11EdgeS001G011082P05AtanH4 q11EdgeS001G011082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9bb0d01658200ef4 : q11EdgeS001G011082P05AtanH3 = N3.frac (16032881432591481366986931630609239136533272450871) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanH3_exact : hsum (-q11EdgeS001G011082P05AtanDown ^ 2) 3 3 = q11EdgeS001G011082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge8 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (-4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P05AtanH3 = N3.frac (16032881432591481366986931630609239136533272450871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9bb0d01658200ef4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P05AtanH4 = N3.frac (13260104561436125707304495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_22b397c167de1478
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4231050480532801607049 : Int) * (13260104561436125707304495 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6233796864064390464800218467124868525997931695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH4) = N3.frac (-6233796864064390464800218467124868525997931695) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6233796864064390464800218467124868525997931695 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16032881432591481366986931630609239136533272450871 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH4)) = N3.frac (16032881432591481366986931630609239136533272450871) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16032881432591481366986931630609239136533272450871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16032881432591481366986931630609239136533272450871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH4)) = q11EdgeS001G011082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P05AtanDown ^ 2) 3 2 q11EdgeS001G011082P05AtanH4 q11EdgeS001G011082P05AtanH3 q11EdgeS001G011082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ed026df2bf84d197 : q11EdgeS001G011082P05AtanH2 = N3.frac (135708044334487135278540847917872452816472090156472056807080862361032774357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanH2_exact : hsum (-q11EdgeS001G011082P05AtanDown ^ 2) 2 4 = q11EdgeS001G011082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge8 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (-4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P05AtanH2 = N3.frac (135708044334487135278540847917872452816472090156472056807080862361032774357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed026df2bf84d197
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P05AtanH3 = N3.frac (16032881432591481366986931630609239136533272450871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9bb0d01658200ef4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4231050480532801607049 : Int) * (16032881432591481366986931630609239136533272450871 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-67835930689691619874611927866454580448833980590120593656563027699789679 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH3) = N3.frac (-67835930689691619874611927866454580448833980590120593656563027699789679) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-67835930689691619874611927866454580448833980590120593656563027699789679 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135708044334487135278540847917872452816472090156472056807080862361032774357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH3)) = N3.frac (135708044334487135278540847917872452816472090156472056807080862361032774357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135708044334487135278540847917872452816472090156472056807080862361032774357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135708044334487135278540847917872452816472090156472056807080862361032774357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH3)) = q11EdgeS001G011082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P05AtanDown ^ 2) 2 3 q11EdgeS001G011082P05AtanH3 q11EdgeS001G011082P05AtanH2 q11EdgeS001G011082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8465912b94705c35 : q11EdgeS001G011082P05AtanH1 = N3.frac (820632446070969586106928396254321131917794205695133012048748385784074984156144509018922097677654281) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanH1_exact : hsum (-q11EdgeS001G011082P05AtanDown ^ 2) 1 5 = q11EdgeS001G011082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge8 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (-4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P05AtanH1 = N3.frac (820632446070969586106928396254321131917794205695133012048748385784074984156144509018922097677654281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8465912b94705c35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P05AtanH2 = N3.frac (135708044334487135278540847917872452816472090156472056807080862361032774357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed026df2bf84d197
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4231050480532801607049 : Int) * (135708044334487135278540847917872452816472090156472056807080862361032774357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-574187586193598538384986873652144068082345137392768126954211075826536756467367579972768597642493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH2) = N3.frac (-574187586193598538384986873652144068082345137392768126954211075826536756467367579972768597642493) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-574187586193598538384986873652144068082345137392768126954211075826536756467367579972768597642493 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820632446070969586106928396254321131917794205695133012048748385784074984156144509018922097677654281 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH2)) = N3.frac (820632446070969586106928396254321131917794205695133012048748385784074984156144509018922097677654281) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820632446070969586106928396254321131917794205695133012048748385784074984156144509018922097677654281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820632446070969586106928396254321131917794205695133012048748385784074984156144509018922097677654281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH2)) = q11EdgeS001G011082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P05AtanDown ^ 2) 1 4 q11EdgeS001G011082P05AtanH2 q11EdgeS001G011082P05AtanH1 q11EdgeS001G011082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e2214f251ddb7800 : q11EdgeS001G011082P05AtanH0 = N3.frac (993008823961696678928386786173265955130152596550669741524988408942133227590502310799978731786848130169858888798943306740837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanH0_exact : hsum (-q11EdgeS001G011082P05AtanDown ^ 2) 0 6 = q11EdgeS001G011082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge8 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (-4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P05AtanH0 = N3.frac (993008823961696678928386786173265955130152596550669741524988408942133227590502310799978731786848130169858888798943306740837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2214f251ddb7800
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P05AtanH1 = N3.frac (820632446070969586106928396254321131917794205695133012048748385784074984156144509018922097677654281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8465912b94705c35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4231050480532801607049 : Int) * (820632446070969586106928396254321131917794205695133012048748385784074984156144509018922097677654281 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1157379101763128089142095047893616486784133688581310914815443326016106885981549132434729226004934932963832410564478208923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH1) = N3.frac (-1157379101763128089142095047893616486784133688581310914815443326016106885981549132434729226004934932963832410564478208923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1157379101763128089142095047893616486784133688581310914815443326016106885981549132434729226004934932963832410564478208923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993008823961696678928386786173265955130152596550669741524988408942133227590502310799978731786848130169858888798943306740837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH1)) = N3.frac (993008823961696678928386786173265955130152596550669741524988408942133227590502310799978731786848130169858888798943306740837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993008823961696678928386786173265955130152596550669741524988408942133227590502310799978731786848130169858888798943306740837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993008823961696678928386786173265955130152596550669741524988408942133227590502310799978731786848130169858888798943306740837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P05AtanDown ^ 2)) * q11EdgeS001G011082P05AtanH1)) = q11EdgeS001G011082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P05AtanDown ^ 2) 0 5 q11EdgeS001G011082P05AtanH1 q11EdgeS001G011082P05AtanH0 q11EdgeS001G011082P05AtanH1_exact hBridge33
theorem q11EdgeS001G011082P05AtanP0_exact : (q11EdgeS001G011082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G011082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d1de13011d7898bc : q11EdgeS001G011082P05AtanP1 = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanP1_exact : (q11EdgeS001G011082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G011082P05AtanP1 = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1de13011d7898bc
  have hBridge2 : q11EdgeS001G011082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge10 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4231050480532801607049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P05AtanP0 * (q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4231050480532801607049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4231050480532801607049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P05AtanP0 * (q11EdgeS001G011082P05AtanDown ^ 2)) = q11EdgeS001G011082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05AtanDown ^ 2) 0 q11EdgeS001G011082P05AtanP0 q11EdgeS001G011082P05AtanP1 q11EdgeS001G011082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_34c795de384596ee : q11EdgeS001G011082P05AtanP2 = N3.frac (17901788168816851390782763219513997006488401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanP2_exact : (q11EdgeS001G011082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G011082P05AtanP2 = N3.frac (17901788168816851390782763219513997006488401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_34c795de384596ee
  have hBridge2 : q11EdgeS001G011082P05AtanP1 = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1de13011d7898bc
  have hBridge3 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge10 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4231050480532801607049 : Int) * (4231050480532801607049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17901788168816851390782763219513997006488401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P05AtanP1 * (q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (17901788168816851390782763219513997006488401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17901788168816851390782763219513997006488401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17901788168816851390782763219513997006488401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P05AtanP1 * (q11EdgeS001G011082P05AtanDown ^ 2)) = q11EdgeS001G011082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05AtanDown ^ 2) 1 q11EdgeS001G011082P05AtanP1 q11EdgeS001G011082P05AtanP2 q11EdgeS001G011082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8f41fb5de1954ee0 : q11EdgeS001G011082P05AtanP3 = N3.frac (75743369434068961614456471225612309350427218927288875332978338649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanP3_exact : (q11EdgeS001G011082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G011082P05AtanP3 = N3.frac (75743369434068961614456471225612309350427218927288875332978338649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f41fb5de1954ee0
  have hBridge2 : q11EdgeS001G011082P05AtanP2 = N3.frac (17901788168816851390782763219513997006488401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_34c795de384596ee
  have hBridge3 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge10 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17901788168816851390782763219513997006488401 : Int) * (4231050480532801607049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (75743369434068961614456471225612309350427218927288875332978338649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P05AtanP2 * (q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (75743369434068961614456471225612309350427218927288875332978338649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75743369434068961614456471225612309350427218927288875332978338649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (75743369434068961614456471225612309350427218927288875332978338649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P05AtanP2 * (q11EdgeS001G011082P05AtanDown ^ 2)) = q11EdgeS001G011082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05AtanDown ^ 2) 2 q11EdgeS001G011082P05AtanP2 q11EdgeS001G011082P05AtanP3 q11EdgeS001G011082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_69eadaba6a122350 : q11EdgeS001G011082P05AtanP4 = N3.frac (320474019641190997349725675917506251190697437918314432615429422228524675339693347536801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanP4_exact : (q11EdgeS001G011082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G011082P05AtanP4 = N3.frac (320474019641190997349725675917506251190697437918314432615429422228524675339693347536801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69eadaba6a122350
  have hBridge2 : q11EdgeS001G011082P05AtanP3 = N3.frac (75743369434068961614456471225612309350427218927288875332978338649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8f41fb5de1954ee0
  have hBridge3 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge10 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75743369434068961614456471225612309350427218927288875332978338649 : Int) * (4231050480532801607049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (320474019641190997349725675917506251190697437918314432615429422228524675339693347536801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P05AtanP3 * (q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (320474019641190997349725675917506251190697437918314432615429422228524675339693347536801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320474019641190997349725675917506251190697437918314432615429422228524675339693347536801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (320474019641190997349725675917506251190697437918314432615429422228524675339693347536801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P05AtanP3 * (q11EdgeS001G011082P05AtanDown ^ 2)) = q11EdgeS001G011082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05AtanDown ^ 2) 3 q11EdgeS001G011082P05AtanP3 q11EdgeS001G011082P05AtanP4 q11EdgeS001G011082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0844442b1249cec8 : q11EdgeS001G011082P05AtanP5 = N3.frac (1355941754801139669790514902703374204511546054425961545590445151212913413644449211097728284260942038468510249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanP5_exact : (q11EdgeS001G011082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G011082P05AtanP5 = N3.frac (1355941754801139669790514902703374204511546054425961545590445151212913413644449211097728284260942038468510249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0844442b1249cec8
  have hBridge2 : q11EdgeS001G011082P05AtanP4 = N3.frac (320474019641190997349725675917506251190697437918314432615429422228524675339693347536801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69eadaba6a122350
  have hBridge3 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge10 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320474019641190997349725675917506251190697437918314432615429422228524675339693347536801 : Int) * (4231050480532801607049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1355941754801139669790514902703374204511546054425961545590445151212913413644449211097728284260942038468510249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P05AtanP4 * (q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (1355941754801139669790514902703374204511546054425961545590445151212913413644449211097728284260942038468510249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1355941754801139669790514902703374204511546054425961545590445151212913413644449211097728284260942038468510249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1355941754801139669790514902703374204511546054425961545590445151212913413644449211097728284260942038468510249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P05AtanP4 * (q11EdgeS001G011082P05AtanDown ^ 2)) = q11EdgeS001G011082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05AtanDown ^ 2) 4 q11EdgeS001G011082P05AtanP4 q11EdgeS001G011082P05AtanP5 q11EdgeS001G011082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fde85b1c5998f8d0 : q11EdgeS001G011082P05AtanP6 = N3.frac (5737058013225852250437087906011356262955736749839634445805722371130734937144315462301715607603165132361740165275033759448127145201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanP6_exact : (q11EdgeS001G011082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G011082P05AtanP6 = N3.frac (5737058013225852250437087906011356262955736749839634445805722371130734937144315462301715607603165132361740165275033759448127145201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fde85b1c5998f8d0
  have hBridge2 : q11EdgeS001G011082P05AtanP5 = N3.frac (1355941754801139669790514902703374204511546054425961545590445151212913413644449211097728284260942038468510249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0844442b1249cec8
  have hBridge3 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65046525507 : Int) * (65046525507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4231050480532801607049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P05AtanDown ^ 2) = (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanDown) := pow_two q11EdgeS001G011082P05AtanDown
  have hBridge10 : (q11EdgeS001G011082P05AtanDown ^ 2) = N3.frac (4231050480532801607049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1355941754801139669790514902703374204511546054425961545590445151212913413644449211097728284260942038468510249 : Int) * (4231050480532801607049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5737058013225852250437087906011356262955736749839634445805722371130734937144315462301715607603165132361740165275033759448127145201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P05AtanP5 * (q11EdgeS001G011082P05AtanDown ^ 2)) = N3.frac (5737058013225852250437087906011356262955736749839634445805722371130734937144315462301715607603165132361740165275033759448127145201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5737058013225852250437087906011356262955736749839634445805722371130734937144315462301715607603165132361740165275033759448127145201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5737058013225852250437087906011356262955736749839634445805722371130734937144315462301715607603165132361740165275033759448127145201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P05AtanP5 * (q11EdgeS001G011082P05AtanDown ^ 2)) = q11EdgeS001G011082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P05AtanDown ^ 2) 5 q11EdgeS001G011082P05AtanP5 q11EdgeS001G011082P05AtanP6 q11EdgeS001G011082P05AtanP5_exact hBridge19
def q11EdgeS001G011082P05AtanSeries : QI := ⟨((1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197 : Rat) / (5005 * 2 ^ 520)), ((1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G011082P05AtanShifted : QI := ⟨((1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197 : Rat) / (5005 * 2 ^ 520)), ((1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G011082P05AtanPositive : QI := ⟨((495335173590845635737696568071701729990069086688368578471568159962176137167161848794953029659621592381151233759555075976886977417247715362081078661206108733999009517946343673 : Rat) / (95462799072265625 * 2 ^ 520)), ((495335173591143652074624152224204520503932772706908647758797886120839114314920806322668185010946790489224621452584098180468929036871176734658113876367958253823511175985295111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G011082P05AtanValue : QI := ⟨((1662138025925 : Rat) / 1099511627776), ((1662138025927 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a9913f0d999234ef : q11EdgeS001G011082P05AtanSeries.lo = N3.frac (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38a383e60fcbce98 : q11EdgeS001G011082P05AtanSeries.hi = N3.frac (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanSeries_exact : atser q11EdgeS001G011082P05AtanRatio = q11EdgeS001G011082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082P05AtanRatio q11EdgeS001G011082P05AtanDown q11EdgeS001G011082P05AtanUp q11EdgeS001G011082P05AtanH0 q11EdgeS001G011082P05AtanP6 q11EdgeS001G011082P05AtanSeries
    q11EdgeS001G011082P05AtanDown_exact q11EdgeS001G011082P05AtanUp_exact q11EdgeS001G011082P05AtanH0_exact q11EdgeS001G011082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P05AtanDown = N3.frac (65046525507) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P05AtanUp = N3.frac (16261631377) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G011082P05AtanH0 = N3.frac (993008823961696678928386786173265955130152596550669741524988408942133227590502310799978731786848130169858888798943306740837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e2214f251ddb7800
  have hBridge7 : q11EdgeS001G011082P05AtanP6 = N3.frac (5737058013225852250437087906011356262955736749839634445805722371130734937144315462301715607603165132361740165275033759448127145201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fde85b1c5998f8d0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65046525507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65046525507 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (65046525507 : Int) * (993008823961696678928386786173265955130152596550669741524988408942133227590502310799978731786848130169858888798943306740837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (64591773796500575816912500513181098871868188376335419560038255620133815875457844710393258152230728586228982452851142396564778959029359 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanH0) = N3.frac (64591773796500575816912500513181098871868188376335419560038255620133815875457844710393258152230728586228982452851142396564778959029359) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65046525507 : Int) * (5737058013225852250437087906011356262955736749839634445805722371130734937144315462301715607603165132361740165275033759448127145201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (373175690392434141759869390377168903790014529710421060138657729380315870520613757458663041199819283916100962811468879104228704593695939141907 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanP6) = N3.frac (373175690392434141759869390377168903790014529710421060138657729380315870520613757458663041199819283916100962811468879104228704593695939141907) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (373175690392434141759869390377168903790014529710421060138657729380315870520613757458663041199819283916100962811468879104228704593695939141907 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (373175690392434141759869390377168903790014529710421060138657729380315870520613757458663041199819283916100962811468879104228704593695939141907 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanP6) / (13 : Rat)) = N3.frac (373175690392434141759869390377168903790014529710421060138657729380315870520613757458663041199819283916100962811468879104228704593695939141907) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((64591773796500575816912500513181098871868188376335419560038255620133815875457844710393258152230728586228982452851142396564778959029359 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (373175690392434141759869390377168903790014529710421060138657729380315870520613757458663041199819283916100962811468879104228704593695939141907 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanH0) - ((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanP6) / (13 : Rat))) = N3.frac (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((64591773796500575816912500513181098871868188376335419560038255620133815875457844710393258152230728586228982452851142396564778959029359 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (373175690392434141759869390377168903790014529710421060138657729380315870520613757458663041199819283916100962811468879104228704593695939141907 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1015126620004863569144828799578286169420703228585349541952186008779527664736688454219397660781103858068480573148633683637503742494460198899136755004119343709587 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanH0) + ((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanP6) / (13 : Rat))) = N3.frac (1015126620004863569144828799578286169420703228585349541952186008779527664736688454219397660781103858068480573148633683637503742494460198899136755004119343709587) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16261631377 : Int) * 1099511627776 - (65046525507 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G011082P05AtanUp - q11EdgeS001G011082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1015126620004863569144828799578286169420703228585349541952186008779527664736688454219397660781103858068480573148633683637503742494460198899136755004119343709587 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanH0) + ((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P05AtanUp - q11EdgeS001G011082P05AtanDown)) = N3.frac (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082P05AtanSeries.lo = N3.frac (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9913f0d999234ef
  have hBridge52 : q11EdgeS001G011082P05AtanSeries.hi = N3.frac (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38a383e60fcbce98
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanH0) - ((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanP6) / (13 : Rat))) = q11EdgeS001G011082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanH0) + ((q11EdgeS001G011082P05AtanDown * q11EdgeS001G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P05AtanUp - q11EdgeS001G011082P05AtanDown)) = q11EdgeS001G011082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c36f269a9bf3fa2d : q11EdgeS001G011082P05AtanShifted.lo = N3.frac (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_477a8e437aba3844 : q11EdgeS001G011082P05AtanShifted.hi = N3.frac (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanShifted_exact : atanS q11EdgeS001G011082P05AtanReduced = q11EdgeS001G011082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082P05AtanReduced q11EdgeS001G011082P05AtanRatio q11EdgeS001G011082P05AtanIndex q11EdgeS001G011082P05AtanSeries q11EdgeS001G011082P05AtanShifted
    q11EdgeS001G011082P05AtanIndex_exact q11EdgeS001G011082P05AtanRatio_exact q11EdgeS001G011082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P05AtanSeries.lo = N3.frac (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9913f0d999234ef
  have hBridge5 : q11EdgeS001G011082P05AtanSeries.hi = N3.frac (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38a383e60fcbce98
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082P05AtanSeries.lo) = N3.frac (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082P05AtanSeries.hi) = N3.frac (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082P05AtanShifted.lo = N3.frac (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36f269a9bf3fa2d
  have hBridge17 : q11EdgeS001G011082P05AtanShifted.hi = N3.frac (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_477a8e437aba3844
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082P05AtanSeries.lo) = q11EdgeS001G011082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082P05AtanSeries.hi) = q11EdgeS001G011082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c357130f7bb50ff0 : q11EdgeS001G011082P05AtanPositive.lo = N3.frac (495335173590845635737696568071701729990069086688368578471568159962176137167161848794953029659621592381151233759555075976886977417247715362081078661206108733999009517946343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_985908345b81885b : q11EdgeS001G011082P05AtanPositive.hi = N3.frac (495335173591143652074624152224204520503932772706908647758797886120839114314920806322668185010946790489224621452584098180468929036871176734658113876367958253823511175985295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P05AtanPositive_exact : atanP q11EdgeS001G011082P05AtanMagnitude = q11EdgeS001G011082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082P05AtanMagnitude q11EdgeS001G011082P05AtanReduced q11EdgeS001G011082P05AtanShifted q11EdgeS001G011082P05AtanPositive
    q11EdgeS001G011082P05AtanReduced_exact q11EdgeS001G011082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P05AtanMagnitude = N3.frac (3824496915036882650077) (226255211725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (226255211725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226255211724999999999 rfl
  have hInt7 : (1 : Int) * 226255211725000000000 < (3824496915036882650077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3598241703311882650076 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082P05AtanShifted.lo = N3.frac (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c36f269a9bf3fa2d
  have hBridge24 : q11EdgeS001G011082P05AtanShifted.hi = N3.frac (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_477a8e437aba3844
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1015126620020487920639160340696351063555818025945621275656224189389577745319613439772190587709805990114313350464288617427766382642051916017411592872077326040467 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495335173590845635737696568071701729990069086688368578471568159962176137167161848794953029659621592381151233759555075976886977417247715362081078661206108733999009517946343673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P05AtanShifted.hi) = N3.frac (495335173590845635737696568071701729990069086688368578471568159962176137167161848794953029659621592381151233759555075976886977417247715362081078661206108733999009517946343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1015126620004863281799547197403997014321272638165293623640998131755311357970236831376177359908510614897938849287785068239762377663423288643034217858246204441197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495335173591143652074624152224204520503932772706908647758797886120839114314920806322668185010946790489224621452584098180468929036871176734658113876367958253823511175985295111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P05AtanShifted.lo) = N3.frac (495335173591143652074624152224204520503932772706908647758797886120839114314920806322668185010946790489224621452584098180468929036871176734658113876367958253823511175985295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082P05AtanPositive.lo = N3.frac (495335173590845635737696568071701729990069086688368578471568159962176137167161848794953029659621592381151233759555075976886977417247715362081078661206108733999009517946343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c357130f7bb50ff0
  have hBridge46 : q11EdgeS001G011082P05AtanPositive.hi = N3.frac (495335173591143652074624152224204520503932772706908647758797886120839114314920806322668185010946790489224621452584098180468929036871176734658113876367958253823511175985295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_985908345b81885b
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (495335173590845635737696568071701729990069086688368578471568159962176137167161848794953029659621592381151233759555075976886977417247715362081078661206108733999009517946343673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495335173590845635737696568071701729990069086688368578471568159962176137167161848794953029659621592381151233759555075976886977417247715362081078661206108733999009517946343673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P05AtanShifted.hi) = q11EdgeS001G011082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (495335173591143652074624152224204520503932772706908647758797886120839114314920806322668185010946790489224621452584098180468929036871176734658113876367958253823511175985295111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495335173591143652074624152224204520503932772706908647758797886120839114314920806322668185010946790489224621452584098180468929036871176734658113876367958253823511175985295111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P05AtanShifted.lo) = q11EdgeS001G011082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082P05AtanValue_exact : atanI q11EdgeS001G011082P05AtanArgument = q11EdgeS001G011082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082P05AtanArgument q11EdgeS001G011082P05AtanMagnitude q11EdgeS001G011082P05AtanPositive q11EdgeS001G011082P05AtanValue
    q11EdgeS001G011082P05AtanMagnitude_exact q11EdgeS001G011082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P05AtanArgument = N3.frac (3824496915036882650077) (226255211725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (226255211725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226255211724999999999 rfl
  have hInt7 : (0 : Int) * 226255211725000000000 ≤ (3824496915036882650077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824496915036882650077 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P05AtanPositive.lo = N3.frac (495335173590845635737696568071701729990069086688368578471568159962176137167161848794953029659621592381151233759555075976886977417247715362081078661206108733999009517946343673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c357130f7bb50ff0
  have hBridge10 : q11EdgeS001G011082P05AtanPositive.hi = N3.frac (495335173591143652074624152224204520503932772706908647758797886120839114314920806322668185010946790489224621452584098180468929036871176734658113876367958253823511175985295111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_985908345b81885b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1662138025925 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (495335173590845635737696568071701729990069086688368578471568159962176137167161848794953029659621592381151233759555075976886977417247715362081078661206108733999009517946343673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 276322541029458377888312142486540685354285021588872799921509734417740910299152025789544425693423723331997876727623246424902493344574097173605840932564269048901416527748661248 rfl
  have hInt13 : (495335173590845635737696568071701729990069086688368578471568159962176137167161848794953029659621592381151233759555075976886977417247715362081078661206108733999009517946343673 : Int) * 1099511627776 < ((1662138025925 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 51343858820945423300008146165901989782600847220037985505767731528682082720955897154270910548399282798805880353545516683120154035669030671032344679132268551098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G011082P05AtanPositive.lo) = N3.frac (1662138025925) 1099511627776 := root129_rdn_cert (1662138025925 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1662138025927 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (495335173591143652074624152224204520503932772706908647758797886120839114314920806322668185010946790489224621452584098180468929036871176734658113876367958253823511175985295111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 276328568898143486853556476114690919437763249861742312860489915990058979061983197246014819985046786830259730716492566423951443925966166707647216157869531327319828135344603135 rfl
  have hInt17 : (495335173591143652074624152224204520503932772706908647758797886120839114314920806322668185010946790489224621452584098180468929036871176734658113876367958253823511175985295111 : Int) * 1099511627776 ≤ (1662138025927 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 51337830952260314334763812537751755699122618947168472566787549956364013958124725697800516256776219300544026364676196684071203454276961136990969453827006272680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G011082P05AtanPositive.hi) = N3.frac (1662138025927) 1099511627776 := root129_rup_cert (1662138025927 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082P05AtanValue.lo = N3.frac (1662138025925) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G011082P05AtanValue.hi = N3.frac (1662138025927) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662138025925 : Int) * 1099511627776 = (1662138025925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082P05AtanPositive.lo) = q11EdgeS001G011082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662138025927 : Int) * 1099511627776 = (1662138025927 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082P05AtanPositive.hi) = q11EdgeS001G011082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082P05 : EV := ⟨⟨((-407463027837 : Rat) / 549755813888), ((-101865756959 : Rat) / 137438953472)⟩, ⟨((233823468419 : Rat) / 549755813888), ((467646936839 : Rat) / 1099511627776)⟩, ⟨((1662138025925 : Rat) / 1099511627776), ((1662138025927 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G011082P05AtU_exact : edge q11EdgeS001G011082P05U q11EdgeS001G011082Y = q11EdgeS001G011082P05 := by
  refine q11Edge082_exact q11EdgeS001G011082P05U q11EdgeS001G011082Y q11EdgeS001G011082P05LogArgument q11EdgeS001G011082P05AtanArgument q11EdgeS001G011082P05LogValue q11EdgeS001G011082P05AtanValue q11EdgeS001G011082P05
    q11EdgeS001G011082P05LogArgument_exact q11EdgeS001G011082P05AtanArgument_exact q11EdgeS001G011082P05LogValue_exact q11EdgeS001G011082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P05U = N3.frac (3824496915036882650077) (2503904686854386802500) := rfl
  have hBridge5 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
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
  have hInt17 : 0 < (2503904686854386802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503904686854386802499 rfl
  have hInt18 : (0 : Int) * 2503904686854386802500 ≤ (3824496915036882650077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824496915036882650077 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082P05LogValue.lo = N3.frac (233823468419) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G011082P05LogValue.hi = N3.frac (467646936839) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (233823468419 : Int) * (549755813888 : Int) = (233823468419 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.lo) = N3.frac (233823468419) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (467646936839 : Int) * (1099511627776 : Int) = (467646936839 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.hi) = N3.frac (467646936839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082P05AtanValue.lo = N3.frac (1662138025925) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G011082P05AtanValue.hi = N3.frac (1662138025927) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((233823468419 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315932345469 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.lo) - (1 : Rat)) = N3.frac (-315932345469) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376536159019611191151553413120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3824496915036882650077 : Int) * (-315932345469 : Int) * (1376536159019611191151553413120000 : Int) = (-1208282280606557150280939003451113 : Int) * 2503904686854386802500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1208282280606557150280939003451113) (1376536159019611191151553413120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (1662138025925 : Int) * (8603350993872569944697208832 : Int) = (1175210596786982543658203125 : Int) * 1001561874741754721 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082P05AtanValue.lo) = N3.frac (1175210596786982543658203125) (8603350993872569944697208832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376536159019611191151553413120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376536159019611191151553413120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1208282280606557150280939003451113 : Int) * 8603350993872569944697208832 + (1175210596786982543658203125 : Int) * 1376536159019611191151553413120000) * (1376536159019611191151553413120000 : Int) = (-1020248585120639943295626503451113 : Int) * 1376536159019611191151553413120000 * 8603350993872569944697208832 := rfl
  have hBridge57 : ((q11EdgeS001G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P05AtanValue.lo)) = N3.frac (-1020248585120639943295626503451113) (1376536159019611191151553413120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((467646936839 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631864690937 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.hi) - (1 : Rat)) = N3.frac (-631864690937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2503904686854386802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2753072318039222382303106826240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3824496915036882650077 : Int) * (-631864690937 : Int) * (2753072318039222382303106826240000 : Int) = (-2416564561209289803646841124252149 : Int) * 2503904686854386802500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2416564561209289803646841124252149) (2753072318039222382303106826240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (1662138025927 : Int) * (8603350993872569944697208832 : Int) = (1175210596788396638731484375 : Int) * 1001561874741754721 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082P05AtanValue.hi) = N3.frac (1175210596788396638731484375) (8603350993872569944697208832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2753072318039222382303106826240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8603350993872569944697208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2753072318039222382303106826240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2416564561209289803646841124252149 : Int) * 8603350993872569944697208832 + (1175210596788396638731484375 : Int) * 2753072318039222382303106826240000) * (2753072318039222382303106826240000 : Int) = (-2040497170237002879252766124252149 : Int) * 2753072318039222382303106826240000 * 8603350993872569944697208832 := rfl
  have hBridge77 : ((q11EdgeS001G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P05AtanValue.hi)) = N3.frac (-2040497170237002879252766124252149) (2753072318039222382303106826240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376536159019611191151553413120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-814926055674 : Int) * 1376536159019611191151553413120000 ≤ (-1020248585120639943295626503451113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334069430425638120553305773965312 rfl
  have hInt80 : (-1020248585120639943295626503451113 : Int) * 1099511627776 < ((-814926055674 : Int)+1) * 1376536159019611191151553413120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1042466728593973070598247639154687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P05AtanValue.lo))) = N3.frac (-814926055674) 1099511627776 := root129_rdn_cert (-814926055674 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2753072318039222382303106826240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-814926055672 : Int)-1) * 2753072318039222382303106826240000 < (-2040497170237002879252766124252149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2617685843561663614213559603429375 rfl
  have hInt84 : (-2040497170237002879252766124252149 : Int) * 1099511627776 ≤ (-814926055672 : Int) * 2753072318039222382303106826240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135386474477558768089547222810624 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P05AtanValue.hi))) = N3.frac (-814926055672) 1099511627776 := root129_rup_cert (-814926055672 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082P05.g.lo = N3.frac (-407463027837) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-814926055674 : Int) * 549755813888 = (-407463027837 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P05AtanValue.lo))) = q11EdgeS001G011082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082P05.g.hi = N3.frac (-101865756959) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-814926055672 : Int) * 137438953472 = (-101865756959 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P05AtanValue.hi))) = q11EdgeS001G011082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082P05.l.lo = N3.frac (233823468419) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (233823468419 : Int) * 549755813888 = (233823468419 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.lo) = q11EdgeS001G011082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082P05.l.hi = N3.frac (467646936839) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (467646936839 : Int) * 1099511627776 = (467646936839 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P05LogValue.hi) = q11EdgeS001G011082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082P05.a.lo = N3.frac (1662138025925) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1662138025925 : Int) * 1099511627776 = (1662138025925 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G011082P05AtanValue.lo = q11EdgeS001G011082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082P05.a.hi = N3.frac (1662138025927) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1662138025927 : Int) * 1099511627776 = (1662138025927 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G011082P05AtanValue.hi = q11EdgeS001G011082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082P05_exact : edge (q11EdgeS001G011082X - pinnedEdge 5) q11EdgeS001G011082Y = q11EdgeS001G011082P05 := by
  rw [q11EdgeS001G011082P05U_exact]
  exact q11EdgeS001G011082P05AtU_exact

end Li2Lean.P0.Q11Data
end
