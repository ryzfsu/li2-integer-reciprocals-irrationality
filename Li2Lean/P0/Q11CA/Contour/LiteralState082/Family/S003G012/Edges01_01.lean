/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082P01U : Rat := ((5061896809630670807423 : Rat) / 2531613081434366322500)
def q11EdgeS003G012082P01LogArgument : Rat := ((26037254712224064656201245093749578751900929 : Rat) / 6409064794089607489162403347122174006250000)
def q11EdgeS003G012082P01AtanArgument : Rat := ((5061896809630670807423 : Rat) / 643782106675000000000)
theorem q11EdgeS003G012082P01U_exact : q11EdgeS003G012082X - pinnedEdge 1 = q11EdgeS003G012082P01U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 32 - (12 : Int) * 5063226162868732645000) * (2531613081434366322500 : Int) = (5061896809630670807423 : Int) * 5063226162868732645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G012082X - pinnedEdge 1) = N3.frac (5061896809630670807423) (2531613081434366322500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082P01U = N3.frac (5061896809630670807423) (2531613081434366322500) := rfl
  have hInt9 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5061896809630670807423 : Int) * 2531613081434366322500 = (5061896809630670807423 : Int) * 2531613081434366322500 := rfl
  have hBridge12 : (q11EdgeS003G012082X - pinnedEdge 1) = q11EdgeS003G012082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082P01LogArgument_exact : q11EdgeS003G012082P01U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082P01LogArgument := by
  have hBridge1 : q11EdgeS003G012082P01U = N3.frac (5061896809630670807423) (2531613081434366322500) := rfl
  have hInt2 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5061896809630670807423 : Int) * (5061896809630670807423 : Int) * (6409064794089607489162403347122174006250000 : Int) = (25622799311349163576645620093749578751900929 : Int) * 2531613081434366322500 * 2531613081434366322500 := rfl
  have hBridge6 : (q11EdgeS003G012082P01U * q11EdgeS003G012082P01U) = N3.frac (25622799311349163576645620093749578751900929) (6409064794089607489162403347122174006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01U ^ 2) = (q11EdgeS003G012082P01U * q11EdgeS003G012082P01U) := pow_two q11EdgeS003G012082P01U
  have hBridge8 : (q11EdgeS003G012082P01U ^ 2) = N3.frac (25622799311349163576645620093749578751900929) (6409064794089607489162403347122174006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25622799311349163576645620093749578751900929 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 6409064794089607489162403347122174006250000) * (6409064794089607489162403347122174006250000 : Int) = (26037254712224064656201245093749578751900929 : Int) * 6409064794089607489162403347122174006250000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082P01U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (26037254712224064656201245093749578751900929) (6409064794089607489162403347122174006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082P01LogArgument = N3.frac (26037254712224064656201245093749578751900929) (6409064794089607489162403347122174006250000) := rfl
  have hInt23 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26037254712224064656201245093749578751900929 : Int) * 6409064794089607489162403347122174006250000 = (26037254712224064656201245093749578751900929 : Int) * 6409064794089607489162403347122174006250000 := rfl
  have hBridge26 : ((q11EdgeS003G012082P01U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082P01AtanArgument_exact : q11EdgeS003G012082P01U / q11EdgeS003G012082Y = q11EdgeS003G012082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G012082P01U = N3.frac (5061896809630670807423) (2531613081434366322500) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5061896809630670807423 : Int) * 1012645232573746529 * (643782106675000000000 : Int) = (5061896809630670807423 : Int) * 2531613081434366322500 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082P01U / q11EdgeS003G012082Y) = N3.frac (5061896809630670807423) (643782106675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082P01AtanArgument = N3.frac (5061896809630670807423) (643782106675000000000) := rfl
  have hInt10 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5061896809630670807423 : Int) * 643782106675000000000 = (5061896809630670807423 : Int) * 643782106675000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082P01U / q11EdgeS003G012082Y) = q11EdgeS003G012082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082P01LogK : Int := 2
def q11EdgeS003G012082P01LogDown : Rat := ((558354947859 : Rat) / 549755813888)
def q11EdgeS003G012082P01LogUp : Rat := ((1116709895719 : Rat) / 1099511627776)
def q11EdgeS003G012082P01LogY : Rat := ((8599133971 : Rat) / 1108110761747)
theorem q11EdgeS003G012082P01LogK_exact : logRed q11EdgeS003G012082P01LogArgument = q11EdgeS003G012082P01LogK := by
  have hBridge1 : q11EdgeS003G012082P01LogArgument = N3.frac (26037254712224064656201245093749578751900929) (6409064794089607489162403347122174006250000) := rfl
  have hInt2 : (6409064794089607489162403347122174006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1266851054831083627058981812159058901067169 : Int) * 26037254712224064656201245093749578751900929 + (-5146667206033785520327705270260722851995114 : Int) * 6409064794089607489162403347122174006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082P01LogArgument.num = (26037254712224064656201245093749578751900929 : Int) ∧ q11EdgeS003G012082P01LogArgument.den = (6409064794089607489162403347122174006250000 : Nat) := N3.canonical hInt2 (1266851054831083627058981812159058901067169) (-5146667206033785520327705270260722851995114) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26037254712224064656201245093749578751900929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26037254712224064656201245093749578751900929 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26037254712224064656201245093749578751900929 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6409064794089607489162403347122174006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6409064794089607489162403347122174006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6409064794089607489162403347122174006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26037254712224064656201245093749578751900929 : Int) * 1 * (25636259176358429956649613388488696025000000 : Int) = (26037254712224064656201245093749578751900929 : Int) * 6409064794089607489162403347122174006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082P01LogArgument / pow2z (2 : Int)) = N3.frac (26037254712224064656201245093749578751900929) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26037254712224064656201245093749578751900929 : Int) * 3 ≤ (4 : Int) * 25636259176358429956649613388488696025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24433272568761525857994718272706047844297213 rfl
  have hBridge42 : (q11EdgeS003G012082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt45 : (2 : Int) * 25636259176358429956649613388488696025000000 ≤ (26037254712224064656201245093749578751900929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26839245783955334055304508504271344205702787 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G012082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G012082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26037254712224064656201245093749578751900929 : Int) - (Nat.log2 6409064794089607489162403347122174006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G012082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G012082P01LogDown_exact : rdn (q11EdgeS003G012082P01LogArgument / pow2z q11EdgeS003G012082P01LogK) = q11EdgeS003G012082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P01LogArgument = N3.frac (26037254712224064656201245093749578751900929) (6409064794089607489162403347122174006250000) := rfl
  have hInt10 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26037254712224064656201245093749578751900929 : Int) * 1 * (25636259176358429956649613388488696025000000 : Int) = (26037254712224064656201245093749578751900929 : Int) * 6409064794089607489162403347122174006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P01LogArgument / pow2z q11EdgeS003G012082P01LogK) = N3.frac (26037254712224064656201245093749578751900929) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25636259176358429956649613388488696025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1116709895718 : Int) * 25636259176358429956649613388488696025000000 ≤ (26037254712224064656201245093749578751900929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24964887498503777942304697117341778126603904 rfl
  have hInt18 : (26037254712224064656201245093749578751900929 : Int) * 1099511627776 < ((1116709895718 : Int)+1) * 25636259176358429956649613388488696025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 671371677854652014344916271146917898396095 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082P01LogArgument / pow2z q11EdgeS003G012082P01LogK)) = N3.frac (1116709895718) 1099511627776 := root129_rdn_cert (1116709895718 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P01LogDown = N3.frac (558354947859) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1116709895718 : Int) * 549755813888 = (558354947859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082P01LogArgument / pow2z q11EdgeS003G012082P01LogK)) = q11EdgeS003G012082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P01LogUp_exact : rup (q11EdgeS003G012082P01LogArgument / pow2z q11EdgeS003G012082P01LogK) = q11EdgeS003G012082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P01LogArgument = N3.frac (26037254712224064656201245093749578751900929) (6409064794089607489162403347122174006250000) := rfl
  have hInt10 : (6409064794089607489162403347122174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26037254712224064656201245093749578751900929 : Int) * 1 * (25636259176358429956649613388488696025000000 : Int) = (26037254712224064656201245093749578751900929 : Int) * 6409064794089607489162403347122174006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P01LogArgument / pow2z q11EdgeS003G012082P01LogK) = N3.frac (26037254712224064656201245093749578751900929) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25636259176358429956649613388488696025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1116709895719 : Int)-1) * 25636259176358429956649613388488696025000000 < (26037254712224064656201245093749578751900929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24964887498503777942304697117341778126603903 rfl
  have hInt18 : (26037254712224064656201245093749578751900929 : Int) * 1099511627776 ≤ (1116709895719 : Int) * 25636259176358429956649613388488696025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 671371677854652014344916271146917898396096 rfl
  have hBridge19 : (rup (q11EdgeS003G012082P01LogArgument / pow2z q11EdgeS003G012082P01LogK)) = N3.frac (1116709895719) 1099511627776 := root129_rup_cert (1116709895719 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P01LogUp = N3.frac (1116709895719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1116709895719 : Int) * 1099511627776 = (1116709895719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082P01LogArgument / pow2z q11EdgeS003G012082P01LogK)) = q11EdgeS003G012082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P01LogY_exact : logCoordinate q11EdgeS003G012082P01LogDown = q11EdgeS003G012082P01LogY := by
  have hBridge1 : q11EdgeS003G012082P01LogDown = N3.frac (558354947859) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((558354947859 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (8599133971 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082P01LogDown - (1 : Rat)) = N3.frac (8599133971) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((558354947859 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1108110761747 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082P01LogDown + (1 : Rat)) = N3.frac (1108110761747) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8599133971 : Int) * 549755813888 * (1108110761747 : Int) = (8599133971 : Int) * 549755813888 * (1108110761747 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082P01LogDown - (1 : Rat)) / (q11EdgeS003G012082P01LogDown + (1 : Rat))) = N3.frac (8599133971) (1108110761747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082P01LogDown = ((q11EdgeS003G012082P01LogDown - (1 : Rat)) / (q11EdgeS003G012082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082P01LogDown = N3.frac (8599133971) (1108110761747) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt23 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8599133971 : Int) * 1108110761747 = (8599133971 : Int) * 1108110761747 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082P01LogDown = q11EdgeS003G012082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082P01LogH0 : Rat := ((9672610141959793685990880863209025638267282592131695803444955181858433168486745877593047790834828115267547397121495213792972 : Rat) / 9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785)
def q11EdgeS003G012082P01LogH1 : Rat := ((2625808549586124062080046657088331051178679643481492896520131557628438245795213980864210182952874307 : Rat) / 7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865)
def q11EdgeS003G012082P01LogH2 : Rat := ((1283071776886703930310107760322559904550522938651113948579386016846037707872 : Rat) / 6415082929815491439060075750661089213837460582800236506613120326324794065985)
def q11EdgeS003G012082P01LogH3 : Rat := ((149275394408929023930493932428667442206757056589535 : Rat) / 1044878818386283739757657549101274806285175941264133)
def q11EdgeS003G012082P01LogH4 : Rat := ((13507669569240143439471668 : Rat) / 121563036569652143250708891)
def q11EdgeS003G012082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P01LogP1 : Rat := ((73945105051206228841 : Rat) / 1227909460299516598492009)
def q11EdgeS003G012082P01LogP2 : Rat := ((5467878561033924939225624482116860203281 : Rat) / 1507761642693050129520429363782503327972836856081)
def q11EdgeS003G012082P01LogP3 : Rat := ((404322854602891929064258367023106194564342945178612665027321 : Rat) / 1851394784939535768848506710147500494613985738181886437694984221161556729)
def q11EdgeS003G012082P01LogP4 : Rat := ((29897695958214425616751190996708477918944912070748172419395036957994876643164961 : Rat) / 2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561)
def q11EdgeS003G012082P01LogP5 : Rat := ((2210788268419189575800325229005397103243316210369529654877624143327878632091618731361375891478840201 : Rat) / 2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049)
def q11EdgeS003G012082P01LogP6 : Rat := ((163476970754231287189131662827146303764698952616732712302446712110114408610905053240441208476084161308851978241676437041 : Rat) / 3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441)
theorem q11EdgeS003G012082P01LogH6_exact : hsum (q11EdgeS003G012082P01LogY ^ 2) 6 0 = q11EdgeS003G012082P01LogH6 := by
  have hBridge1 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt2 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge6 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge8 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082P01LogH5_exact : hsum (q11EdgeS003G012082P01LogY ^ 2) 5 1 = q11EdgeS003G012082P01LogH5 := by
  have hBridge1 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt2 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge6 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge8 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73945105051206228841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1227909460299516598492009 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH6)) = q11EdgeS003G012082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 5 0 q11EdgeS003G012082P01LogH6 q11EdgeS003G012082P01LogH5 q11EdgeS003G012082P01LogH6_exact hBridge32
theorem q11EdgeS003G012082P01LogH4_exact : hsum (q11EdgeS003G012082P01LogY ^ 2) 4 2 = q11EdgeS003G012082P01LogH4 := by
  have hBridge1 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt2 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge6 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge8 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P01LogH4 = N3.frac (13507669569240143439471668) (121563036569652143250708891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13507004063294682583412099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73945105051206228841 : Int) * (1 : Int) * (13507004063294682583412099 : Int) = (73945105051206228841 : Int) * 1227909460299516598492009 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH5) = N3.frac (73945105051206228841) (13507004063294682583412099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13507004063294682583412099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121563036569652143250708891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13507004063294682583412099 + (73945105051206228841 : Int) * 9) * (121563036569652143250708891 : Int) = (13507669569240143439471668 : Int) * 9 * 13507004063294682583412099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH5)) = N3.frac (13507669569240143439471668) (121563036569652143250708891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121563036569652143250708891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121563036569652143250708891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13507669569240143439471668 : Int) * 121563036569652143250708891 = (13507669569240143439471668 : Int) * 121563036569652143250708891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH5)) = q11EdgeS003G012082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 4 1 q11EdgeS003G012082P01LogH5 q11EdgeS003G012082P01LogH4 q11EdgeS003G012082P01LogH5_exact hBridge32
theorem q11EdgeS003G012082P01LogH3_exact : hsum (q11EdgeS003G012082P01LogY ^ 2) 3 3 = q11EdgeS003G012082P01LogH3 := by
  have hBridge1 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt2 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge6 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge8 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P01LogH3 = N3.frac (149275394408929023930493932428667442206757056589535) (1044878818386283739757657549101274806285175941264133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P01LogH4 = N3.frac (13507669569240143439471668) (121563036569652143250708891) := rfl
  have hInt19 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121563036569652143250708891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149268402626611962822522507014467829469310848752019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73945105051206228841 : Int) * (13507669569240143439471668 : Int) * (149268402626611962822522507014467829469310848752019 : Int) = (998826045294443995917916314230391063743976788 : Int) * 1227909460299516598492009 * 121563036569652143250708891 := rfl
  have hBridge23 : ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH4) = N3.frac (998826045294443995917916314230391063743976788) (149268402626611962822522507014467829469310848752019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149268402626611962822522507014467829469310848752019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1044878818386283739757657549101274806285175941264133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149268402626611962822522507014467829469310848752019 + (998826045294443995917916314230391063743976788 : Int) * 7) * (1044878818386283739757657549101274806285175941264133 : Int) = (149275394408929023930493932428667442206757056589535 : Int) * 7 * 149268402626611962822522507014467829469310848752019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH4)) = N3.frac (149275394408929023930493932428667442206757056589535) (1044878818386283739757657549101274806285175941264133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1044878818386283739757657549101274806285175941264133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1044878818386283739757657549101274806285175941264133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149275394408929023930493932428667442206757056589535 : Int) * 1044878818386283739757657549101274806285175941264133 = (149275394408929023930493932428667442206757056589535 : Int) * 1044878818386283739757657549101274806285175941264133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH4)) = q11EdgeS003G012082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 3 2 q11EdgeS003G012082P01LogH4 q11EdgeS003G012082P01LogH3 q11EdgeS003G012082P01LogH4_exact hBridge32
theorem q11EdgeS003G012082P01LogH2_exact : hsum (q11EdgeS003G012082P01LogY ^ 2) 2 4 = q11EdgeS003G012082P01LogH2 := by
  have hBridge1 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt2 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge6 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge8 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P01LogH2 = N3.frac (1283071776886703930310107760322559904550522938651113948579386016846037707872) (6415082929815491439060075750661089213837460582800236506613120326324794065985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P01LogH3 = N3.frac (149275394408929023930493932428667442206757056589535) (1044878818386283739757657549101274806285175941264133) := rfl
  have hInt19 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1044878818386283739757657549101274806285175941264133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1283016585963098287812015150132217842767492116560047301322624065264958813197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73945105051206228841 : Int) * (149275394408929023930493932428667442206757056589535 : Int) * (1283016585963098287812015150132217842767492116560047301322624065264958813197 : Int) = (11038184721128499618522038068412356606164418213329451352390316215778935 : Int) * 1227909460299516598492009 * 1044878818386283739757657549101274806285175941264133 := rfl
  have hBridge23 : ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH3) = N3.frac (11038184721128499618522038068412356606164418213329451352390316215778935) (1283016585963098287812015150132217842767492116560047301322624065264958813197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1283016585963098287812015150132217842767492116560047301322624065264958813197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6415082929815491439060075750661089213837460582800236506613120326324794065985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1283016585963098287812015150132217842767492116560047301322624065264958813197 + (11038184721128499618522038068412356606164418213329451352390316215778935 : Int) * 5) * (6415082929815491439060075750661089213837460582800236506613120326324794065985 : Int) = (1283071776886703930310107760322559904550522938651113948579386016846037707872 : Int) * 5 * 1283016585963098287812015150132217842767492116560047301322624065264958813197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH3)) = N3.frac (1283071776886703930310107760322559904550522938651113948579386016846037707872) (6415082929815491439060075750661089213837460582800236506613120326324794065985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6415082929815491439060075750661089213837460582800236506613120326324794065985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6415082929815491439060075750661089213837460582800236506613120326324794065985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1283071776886703930310107760322559904550522938651113948579386016846037707872 : Int) * 6415082929815491439060075750661089213837460582800236506613120326324794065985 = (1283071776886703930310107760322559904550522938651113948579386016846037707872 : Int) * 6415082929815491439060075750661089213837460582800236506613120326324794065985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH3)) = q11EdgeS003G012082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 2 3 q11EdgeS003G012082P01LogH3 q11EdgeS003G012082P01LogH2 q11EdgeS003G012082P01LogH3_exact hBridge32
theorem q11EdgeS003G012082P01LogH1_exact : hsum (q11EdgeS003G012082P01LogY ^ 2) 1 5 = q11EdgeS003G012082P01LogH1 := by
  have hBridge1 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt2 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge6 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge8 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P01LogH1 = N3.frac (2625808549586124062080046657088331051178679643481492896520131557628438245795213980864210182952874307) (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P01LogH2 = N3.frac (1283071776886703930310107760322559904550522938651113948579386016846037707872) (6415082929815491439060075750661089213837460582800236506613120326324794065985) := rfl
  have hInt19 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6415082929815491439060075750661089213837460582800236506613120326324794065985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73945105051206228841 : Int) * (1283071776886703930310107760322559904550522938651113948579386016846037707872 : Int) * (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 : Int) = (94876877330125162257382656884040020081225378950810374137456044561735174376448054493408739136352 : Int) * 1227909460299516598492009 * 6415082929815491439060075750661089213837460582800236506613120326324794065985 := rfl
  have hBridge23 : ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH2) = N3.frac (94876877330125162257382656884040020081225378950810374137456044561735174376448054493408739136352) (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 + (94876877330125162257382656884040020081225378950810374137456044561735174376448054493408739136352 : Int) * 3) * (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 : Int) = (2625808549586124062080046657088331051178679643481492896520131557628438245795213980864210182952874307 : Int) * 3 * 7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH2)) = N3.frac (2625808549586124062080046657088331051178679643481492896520131557628438245795213980864210182952874307) (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2625808549586124062080046657088331051178679643481492896520131557628438245795213980864210182952874307 : Int) * 7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 = (2625808549586124062080046657088331051178679643481492896520131557628438245795213980864210182952874307 : Int) * 7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH2)) = q11EdgeS003G012082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 1 4 q11EdgeS003G012082P01LogH2 q11EdgeS003G012082P01LogH1 q11EdgeS003G012082P01LogH2_exact hBridge32
theorem q11EdgeS003G012082P01LogH0_exact : hsum (q11EdgeS003G012082P01LogY ^ 2) 0 6 = q11EdgeS003G012082P01LogH0 := by
  have hBridge1 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt2 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge6 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge8 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P01LogH0 = N3.frac (9672610141959793685990880863209025638267282592131695803444955181858433168486745877593047790834828115267547397121495213792972) (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P01LogH1 = N3.frac (2625808549586124062080046657088331051178679643481492896520131557628438245795213980864210182952874307) (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865) := rfl
  have hInt19 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (73945105051206228841 : Int) * (2625808549586124062080046657088331051178679643481492896520131557628438245795213980864210182952874307 : Int) * (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 : Int) = (194165689043501403796296933024382993436989974556023110394276881850174206174690494376098345847214842257924593882951288187 : Int) * 1227909460299516598492009 * 7877141018126381810753367823294341033475795254307626258437982304751629531862512598429150322641213865 := rfl
  have hBridge23 : ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH1) = N3.frac (194165689043501403796296933024382993436989974556023110394276881850174206174690494376098345847214842257924593882951288187) (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 + (194165689043501403796296933024382993436989974556023110394276881850174206174690494376098345847214842257924593882951288187 : Int) * 1) * (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 : Int) = (9672610141959793685990880863209025638267282592131695803444955181858433168486745877593047790834828115267547397121495213792972 : Int) * 1 * 9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH1)) = N3.frac (9672610141959793685990880863209025638267282592131695803444955181858433168486745877593047790834828115267547397121495213792972) (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9672610141959793685990880863209025638267282592131695803444955181858433168486745877593047790834828115267547397121495213792972 : Int) * 9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 = (9672610141959793685990880863209025638267282592131695803444955181858433168486745877593047790834828115267547397121495213792972 : Int) * 9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P01LogY ^ 2) * q11EdgeS003G012082P01LogH1)) = q11EdgeS003G012082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 0 5 q11EdgeS003G012082P01LogH1 q11EdgeS003G012082P01LogH0 q11EdgeS003G012082P01LogH1_exact hBridge32
theorem q11EdgeS003G012082P01LogP0_exact : (q11EdgeS003G012082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P01LogP0 := by
  have hBridge1 : q11EdgeS003G012082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082P01LogP1_exact : (q11EdgeS003G012082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P01LogP1 := by
  have hBridge1 : q11EdgeS003G012082P01LogP1 = N3.frac (73945105051206228841) (1227909460299516598492009) := rfl
  have hBridge2 : q11EdgeS003G012082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt4 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge8 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge10 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (73945105051206228841 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1 * 1227909460299516598492009 := rfl
  have hBridge15 : (q11EdgeS003G012082P01LogP0 * (q11EdgeS003G012082P01LogY ^ 2)) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73945105051206228841 : Int) * 1227909460299516598492009 = (73945105051206228841 : Int) * 1227909460299516598492009 := rfl
  have hBridge19 : (q11EdgeS003G012082P01LogP0 * (q11EdgeS003G012082P01LogY ^ 2)) = q11EdgeS003G012082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 0 q11EdgeS003G012082P01LogP0 q11EdgeS003G012082P01LogP1 q11EdgeS003G012082P01LogP0_exact hBridge19
theorem q11EdgeS003G012082P01LogP2_exact : (q11EdgeS003G012082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P01LogP2 := by
  have hBridge1 : q11EdgeS003G012082P01LogP2 = N3.frac (5467878561033924939225624482116860203281) (1507761642693050129520429363782503327972836856081) := rfl
  have hBridge2 : q11EdgeS003G012082P01LogP1 = N3.frac (73945105051206228841) (1227909460299516598492009) := rfl
  have hBridge3 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt4 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge8 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge10 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge9.trans hBridge8
  have hInt11 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1507761642693050129520429363782503327972836856081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73945105051206228841 : Int) * (73945105051206228841 : Int) * (1507761642693050129520429363782503327972836856081 : Int) = (5467878561033924939225624482116860203281 : Int) * 1227909460299516598492009 * 1227909460299516598492009 := rfl
  have hBridge15 : (q11EdgeS003G012082P01LogP1 * (q11EdgeS003G012082P01LogY ^ 2)) = N3.frac (5467878561033924939225624482116860203281) (1507761642693050129520429363782503327972836856081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1507761642693050129520429363782503327972836856081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1507761642693050129520429363782503327972836856081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5467878561033924939225624482116860203281 : Int) * 1507761642693050129520429363782503327972836856081 = (5467878561033924939225624482116860203281 : Int) * 1507761642693050129520429363782503327972836856081 := rfl
  have hBridge19 : (q11EdgeS003G012082P01LogP1 * (q11EdgeS003G012082P01LogY ^ 2)) = q11EdgeS003G012082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 1 q11EdgeS003G012082P01LogP1 q11EdgeS003G012082P01LogP2 q11EdgeS003G012082P01LogP1_exact hBridge19
theorem q11EdgeS003G012082P01LogP3_exact : (q11EdgeS003G012082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P01LogP3 := by
  have hBridge1 : q11EdgeS003G012082P01LogP3 = N3.frac (404322854602891929064258367023106194564342945178612665027321) (1851394784939535768848506710147500494613985738181886437694984221161556729) := rfl
  have hBridge2 : q11EdgeS003G012082P01LogP2 = N3.frac (5467878561033924939225624482116860203281) (1507761642693050129520429363782503327972836856081) := rfl
  have hBridge3 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt4 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge8 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge10 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge9.trans hBridge8
  have hInt11 : (1507761642693050129520429363782503327972836856081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1851394784939535768848506710147500494613985738181886437694984221161556729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5467878561033924939225624482116860203281 : Int) * (73945105051206228841 : Int) * (1851394784939535768848506710147500494613985738181886437694984221161556729 : Int) = (404322854602891929064258367023106194564342945178612665027321 : Int) * 1507761642693050129520429363782503327972836856081 * 1227909460299516598492009 := rfl
  have hBridge15 : (q11EdgeS003G012082P01LogP2 * (q11EdgeS003G012082P01LogY ^ 2)) = N3.frac (404322854602891929064258367023106194564342945178612665027321) (1851394784939535768848506710147500494613985738181886437694984221161556729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1851394784939535768848506710147500494613985738181886437694984221161556729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1851394784939535768848506710147500494613985738181886437694984221161556729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (404322854602891929064258367023106194564342945178612665027321 : Int) * 1851394784939535768848506710147500494613985738181886437694984221161556729 = (404322854602891929064258367023106194564342945178612665027321 : Int) * 1851394784939535768848506710147500494613985738181886437694984221161556729 := rfl
  have hBridge19 : (q11EdgeS003G012082P01LogP2 * (q11EdgeS003G012082P01LogY ^ 2)) = q11EdgeS003G012082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 2 q11EdgeS003G012082P01LogP2 q11EdgeS003G012082P01LogP3 q11EdgeS003G012082P01LogP2_exact hBridge19
theorem q11EdgeS003G012082P01LogP4_exact : (q11EdgeS003G012082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P01LogP4 := by
  have hBridge1 : q11EdgeS003G012082P01LogP4 = N3.frac (29897695958214425616751190996708477918944912070748172419395036957994876643164961) (2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561) := rfl
  have hBridge2 : q11EdgeS003G012082P01LogP3 = N3.frac (404322854602891929064258367023106194564342945178612665027321) (1851394784939535768848506710147500494613985738181886437694984221161556729) := rfl
  have hBridge3 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt4 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge8 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge10 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge9.trans hBridge8
  have hInt11 : (1851394784939535768848506710147500494613985738181886437694984221161556729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (404322854602891929064258367023106194564342945178612665027321 : Int) * (73945105051206228841 : Int) * (2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561 : Int) = (29897695958214425616751190996708477918944912070748172419395036957994876643164961 : Int) * 1851394784939535768848506710147500494613985738181886437694984221161556729 * 1227909460299516598492009 := rfl
  have hBridge15 : (q11EdgeS003G012082P01LogP3 * (q11EdgeS003G012082P01LogY ^ 2)) = N3.frac (29897695958214425616751190996708477918944912070748172419395036957994876643164961) (2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29897695958214425616751190996708477918944912070748172419395036957994876643164961 : Int) * 2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561 = (29897695958214425616751190996708477918944912070748172419395036957994876643164961 : Int) * 2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561 := rfl
  have hBridge19 : (q11EdgeS003G012082P01LogP3 * (q11EdgeS003G012082P01LogY ^ 2)) = q11EdgeS003G012082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 3 q11EdgeS003G012082P01LogP3 q11EdgeS003G012082P01LogP4 q11EdgeS003G012082P01LogP3_exact hBridge19
theorem q11EdgeS003G012082P01LogP5_exact : (q11EdgeS003G012082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P01LogP5 := by
  have hBridge1 : q11EdgeS003G012082P01LogP5 = N3.frac (2210788268419189575800325229005397103243316210369529654877624143327878632091618731361375891478840201) (2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049) := rfl
  have hBridge2 : q11EdgeS003G012082P01LogP4 = N3.frac (29897695958214425616751190996708477918944912070748172419395036957994876643164961) (2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561) := rfl
  have hBridge3 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt4 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge8 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge10 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge9.trans hBridge8
  have hInt11 : (2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29897695958214425616751190996708477918944912070748172419395036957994876643164961 : Int) * (73945105051206228841 : Int) * (2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049 : Int) = (2210788268419189575800325229005397103243316210369529654877624143327878632091618731361375891478840201 : Int) * 2273345171176444967028388982191729013990128500521681459866661559812880095775616911523564306678561 * 1227909460299516598492009 := rfl
  have hBridge15 : (q11EdgeS003G012082P01LogP4 * (q11EdgeS003G012082P01LogY ^ 2)) = N3.frac (2210788268419189575800325229005397103243316210369529654877624143327878632091618731361375891478840201) (2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2210788268419189575800325229005397103243316210369529654877624143327878632091618731361375891478840201 : Int) * 2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049 = (2210788268419189575800325229005397103243316210369529654877624143327878632091618731361375891478840201 : Int) * 2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049 := rfl
  have hBridge19 : (q11EdgeS003G012082P01LogP4 * (q11EdgeS003G012082P01LogY ^ 2)) = q11EdgeS003G012082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 4 q11EdgeS003G012082P01LogP4 q11EdgeS003G012082P01LogP5 q11EdgeS003G012082P01LogP4_exact hBridge19
theorem q11EdgeS003G012082P01LogP6_exact : (q11EdgeS003G012082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P01LogP6 := by
  have hBridge1 : q11EdgeS003G012082P01LogP6 = N3.frac (163476970754231287189131662827146303764698952616732712302446712110114408610905053240441208476084161308851978241676437041) (3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441) := rfl
  have hBridge2 : q11EdgeS003G012082P01LogP5 = N3.frac (2210788268419189575800325229005397103243316210369529654877624143327878632091618731361375891478840201) (2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049) := rfl
  have hBridge3 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hInt4 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge8 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge10 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge9.trans hBridge8
  have hInt11 : (2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2210788268419189575800325229005397103243316210369529654877624143327878632091618731361375891478840201 : Int) * (73945105051206228841 : Int) * (3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441 : Int) = (163476970754231287189131662827146303764698952616732712302446712110114408610905053240441208476084161308851978241676437041 : Int) * 2791462042213780717052549658376912339184371025153575694180248457424699276848649693246369896822216710079448621220090119049 * 1227909460299516598492009 := rfl
  have hBridge15 : (q11EdgeS003G012082P01LogP5 * (q11EdgeS003G012082P01LogY ^ 2)) = N3.frac (163476970754231287189131662827146303764698952616732712302446712110114408610905053240441208476084161308851978241676437041) (3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163476970754231287189131662827146303764698952616732712302446712110114408610905053240441208476084161308851978241676437041 : Int) * 3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441 = (163476970754231287189131662827146303764698952616732712302446712110114408610905053240441208476084161308851978241676437041 : Int) * 3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441 := rfl
  have hBridge19 : (q11EdgeS003G012082P01LogP5 * (q11EdgeS003G012082P01LogY ^ 2)) = q11EdgeS003G012082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01LogY ^ 2) 5 q11EdgeS003G012082P01LogP5 q11EdgeS003G012082P01LogP6 q11EdgeS003G012082P01LogP5_exact hBridge19
def q11EdgeS003G012082P01LogPositive : QI := ⟨((770655959249 : Rat) / 549755813888), ((385327979625 : Rat) / 274877906944)⟩
theorem q11EdgeS003G012082P01LogPositive_exact : logPos q11EdgeS003G012082P01LogArgument q11EdgeS003G012082P01LogK = q11EdgeS003G012082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082P01LogArgument q11EdgeS003G012082P01LogK q11EdgeS003G012082P01LogDown q11EdgeS003G012082P01LogUp q11EdgeS003G012082P01LogY q11EdgeS003G012082P01LogH0 q11EdgeS003G012082P01LogP6 q11EdgeS003G012082P01LogPositive
    q11EdgeS003G012082P01LogDown_exact q11EdgeS003G012082P01LogUp_exact q11EdgeS003G012082P01LogY_exact q11EdgeS003G012082P01LogH0_exact q11EdgeS003G012082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P01LogDown = N3.frac (558354947859) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G012082P01LogUp = N3.frac (1116709895719) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082P01LogY = N3.frac (8599133971) (1108110761747) := rfl
  have hBridge7 : q11EdgeS003G012082P01LogH0 = N3.frac (9672610141959793685990880863209025638267282592131695803444955181858433168486745877593047790834828115267547397121495213792972) (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785) := rfl
  have hBridge8 : q11EdgeS003G012082P01LogP6 = N3.frac (163476970754231287189131662827146303764698952616732712302446712110114408610905053240441208476084161308851978241676437041) (3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (558354947859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 558354947858 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1108110761747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1108110761746 rfl
  have hInt15 : (0 : Int) * 1108110761747 ≤ (8599133971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8599133971 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G012082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8599133971 : Int) * (9672610141959793685990880863209025638267282592131695803444955181858433168486745877593047790834828115267547397121495213792972 : Int) * (10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395 : Int) = (83176070459965594401355490427034536439834147315856602689241652932891335571967543139254584971594272895943070576440077107241053286251812 : Int) * 1108110761747 * 9672415976270750184587084566276001255273845602157139780334560904976582994280571187098671692488980900425289472527612262504785 := rfl
  have hBridge21 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0) = N3.frac (83176070459965594401355490427034536439834147315856602689241652932891335571967543139254584971594272895943070576440077107241053286251812) (10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (83176070459965594401355490427034536439834147315856602689241652932891335571967543139254584971594272895943070576440077107241053286251812 : Int) * (10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395 : Int) = (166352140919931188802710980854069072879668294631713205378483305865782671143935086278509169943188545791886141152880154214482106572503624 : Int) * 1 * 10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0)) = N3.frac (166352140919931188802710980854069072879668294631713205378483305865782671143935086278509169943188545791886141152880154214482106572503624) (10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3798229869772258935908695894579823466784347710907233872371625806485507176561874231388201172757472517512317514769578023614567629572853871731853501417893643427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8599133971 : Int) * (163476970754231287189131662827146303764698952616732712302446712110114408610905053240441208476084161308851978241676437041 : Int) * (3798229869772258935908695894579823466784347710907233872371625806485507176561874231388201172757472517512317514769578023614567629572853871731853501417893643427 : Int) = (1405760372688883753659119183808631681690107954034665609386939148523341903782608564375441626834988452565992869108552697749505819811 : Int) * 1108110761747 * 3427662649701309900537837479657919204594640756381064715023528649193337520178139578427152290485147410746886879967456181285904741928846794685179441 := rfl
  have hBridge31 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) = N3.frac (1405760372688883753659119183808631681690107954034665609386939148523341903782608564375441626834988452565992869108552697749505819811) (3798229869772258935908695894579823466784347710907233872371625806485507176561874231388201172757472517512317514769578023614567629572853871731853501417893643427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1108110761747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (8599133971 : Int) * (8599133971 : Int) * (1227909460299516598492009 : Int) = (73945105051206228841 : Int) * 1108110761747 * 1108110761747 := rfl
  have hBridge36 : (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) = N3.frac (73945105051206228841) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G012082P01LogY ^ 2) = (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogY) := pow_two q11EdgeS003G012082P01LogY
  have hBridge38 : (q11EdgeS003G012082P01LogY ^ 2) = N3.frac (73945105051206228841) (1227909460299516598492009) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1227909460299516598492009 - (73945105051206228841 : Int) * 1) * (1227909460299516598492009 : Int) = (1227835515194465392263168 : Int) * 1 * 1227909460299516598492009 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2)) = N3.frac (1227835515194465392263168) (1227909460299516598492009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3798229869772258935908695894579823466784347710907233872371625806485507176561874231388201172757472517512317514769578023614567629572853871731853501417893643427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1227909460299516598492009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3798001139140392617018883197026495984404369029382172711067411239310138366036498037213252421643753500328876778732940608596409629478809602786816358411145314304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1227835515194465392263168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1405760372688883753659119183808631681690107954034665609386939148523341903782608564375441626834988452565992869108552697749505819811 : Int) * 1227909460299516598492009 * (3798001139140392617018883197026495984404369029382172711067411239310138366036498037213252421643753500328876778732940608596409629478809602786816358411145314304 : Int) = (1405760372688883753659119183808631681690107954034665609386939148523341903782608564375441626834988452565992869108552697749505819811 : Int) * 3798229869772258935908695894579823466784347710907233872371625806485507176561874231388201172757472517512317514769578023614567629572853871731853501417893643427 * (1227835515194465392263168 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2))) = N3.frac (1405760372688883753659119183808631681690107954034665609386939148523341903782608564375441626834988452565992869108552697749505819811) (3798001139140392617018883197026495984404369029382172711067411239310138366036498037213252421643753500328876778732940608596409629478809602786816358411145314304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3798001139140392617018883197026495984404369029382172711067411239310138366036498037213252421643753500328876778732940608596409629478809602786816358411145314304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1899000569570196308509441598513247992202184514691086355533705619655069183018249018606626210821876750164438389366470304298204814739404801393408179205572657152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1405760372688883753659119183808631681690107954034665609386939148523341903782608564375441626834988452565992869108552697749505819811 : Int) * (1899000569570196308509441598513247992202184514691086355533705619655069183018249018606626210821876750164438389366470304298204814739404801393408179205572657152 : Int) = (1405760372688883753659119183808631681690107954034665609386939148523341903782608564375441626834988452565992869108552697749505819811 : Int) * 1 * 3798001139140392617018883197026495984404369029382172711067411239310138366036498037213252421643753500328876778732940608596409629478809602786816358411145314304 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2)))) = N3.frac (1405760372688883753659119183808631681690107954034665609386939148523341903782608564375441626834988452565992869108552697749505819811) (1899000569570196308509441598513247992202184514691086355533705619655069183018249018606626210821876750164438389366470304298204814739404801393408179205572657152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G012082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G012082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G012082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G012082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1116709895719 : Int) * 549755813888 - (558354947859 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G012082P01LogUp - q11EdgeS003G012082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1116709895718 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (558354947859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1116709895718 : Int) = (1 : Int) * 1099511627776 * (558354947859 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G012082P01LogUp - q11EdgeS003G012082P01LogDown) / q11EdgeS003G012082P01LogDown) = N3.frac (1) (1116709895718) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1899000569570196308509441598513247992202184514691086355533705619655069183018249018606626210821876750164438389366470304298204814739404801393408179205572657152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((166352140919931188802710980854069072879668294631713205378483305865782671143935086278509169943188545791886141152880154214482106572503624 : Int) * 1899000569570196308509441598513247992202184514691086355533705619655069183018249018606626210821876750164438389366470304298204814739404801393408179205572657152 - (1405760372688883753659119183808631681690107954034665609386939148523341903782608564375441626834988452565992869108552697749505819811 : Int) * 10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395) * (243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840 : Int) = (3782464197224555913073168153636172404817380021715375714472174361876104272510120813050984441073504654543402432313647333229061937271577193464086764462553896863 : Int) * 10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395 * 1899000569570196308509441598513247992202184514691086355533705619655069183018249018606626210821876750164438389366470304298204814739404801393408179205572657152 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2))))) = N3.frac (3782464197224555913073168153636172404817380021715375714472174361876104272510120813050984441073504654543402432313647333229061937271577193464086764462553896863) (243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G012082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3782464197224555913073168153636172404817380021715375714472174361876104272510120813050984441073504654543402432313647333229061937271577193464086764462553896863 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840) * (23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000 : Int) = (32580321579448184593067618690567395070006705562155218768802299218869906165964822282053307280973934196017130562200681683442998763435190282936518455384880167165505744683954031 : Int) * 243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2))))) + ((q11EdgeS003G012082P01LogK : Rat) * L2.lo)) = N3.frac (32580321579448184593067618690567395070006705562155218768802299218869906165964822282053307280973934196017130562200681683442998763435190282936518455384880167165505744683954031) (23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1899000569570196308509441598513247992202184514691086355533705619655069183018249018606626210821876750164438389366470304298204814739404801393408179205572657152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (731115219284525578776135015427600476997841038156068246880476663567201635462025872163551091166422548813308779906091067154808853674670848536462148994145473003520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((166352140919931188802710980854069072879668294631713205378483305865782671143935086278509169943188545791886141152880154214482106572503624 : Int) * 1899000569570196308509441598513247992202184514691086355533705619655069183018249018606626210821876750164438389366470304298204814739404801393408179205572657152 + (1405760372688883753659119183808631681690107954034665609386939148523341903782608564375441626834988452565992869108552697749505819811 : Int) * 10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395) * (731115219284525578776135015427600476997841038156068246880476663567201635462025872163551091166422548813308779906091067154808853674670848536462148994145473003520 : Int) = (11347392591673667739219505543344004184892630382667898676062917987011437424222881667096097686193779876238801866030994662628294287629240793977837560507142945059 : Int) * 10718108235399233663357935137394006858026629251292414068381286534924367064989409882378169148015830363974001473665552253695235432582459395 * 1899000569570196308509441598513247992202184514691086355533705619655069183018249018606626210821876750164438389366470304298204814739404801393408179205572657152 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2))))) = N3.frac (11347392591673667739219505543344004184892630382667898676062917987011437424222881667096097686193779876238801866030994662628294287629240793977837560507142945059) (731115219284525578776135015427600476997841038156068246880476663567201635462025872163551091166422548813308779906091067154808853674670848536462148994145473003520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (731115219284525578776135015427600476997841038156068246880476663567201635462025872163551091166422548813308779906091067154808853674670848536462148994145473003520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1116709895718 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11347392591673667739219505543344004184892630382667898676062917987011437424222881667096097686193779876238801866030994662628294287629240793977837560507142945059 : Int) * 1116709895718 + (1 : Int) * 731115219284525578776135015427600476997841038156068246880476663567201635462025872163551091166422548813308779906091067154808853674670848536462148994145473003520) * (243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840 : Int) = (3782464197442790813676560410566921003650178843984406344969916705746155269767474657637088666508579985745184857641986015477102432096384590983247546775378651233 : Int) * 731115219284525578776135015427600476997841038156068246880476663567201635462025872163551091166422548813308779906091067154808853674670848536462148994145473003520 * 1116709895718 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2))))) + ((q11EdgeS003G012082P01LogUp - q11EdgeS003G012082P01LogDown) / q11EdgeS003G012082P01LogDown)) = N3.frac (3782464197442790813676560410566921003650178843984406344969916705746155269767474657637088666508579985745184857641986015477102432096384590983247546775378651233) (243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G012082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3782464197442790813676560410566921003650178843984406344969916705746155269767474657637088666508579985745184857641986015477102432096384590983247546775378651233 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840) * (23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000 : Int) = (32580321579468997095078994346992912373284378218458061635238587070455367130343592946932556724893728842532418897947378827772411193381028077140820291217088672166031037970223249 : Int) * 243705073094841859592045005142533492332613679385356082293492221189067211820675290721183697055474182937769593302030355718269617891556949512154049664715157667840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2))))) + ((q11EdgeS003G012082P01LogUp - q11EdgeS003G012082P01LogDown) / q11EdgeS003G012082P01LogDown)) + ((q11EdgeS003G012082P01LogK : Rat) * L2.hi)) = N3.frac (32580321579468997095078994346992912373284378218458061635238587070455367130343592946932556724893728842532418897947378827772411193381028077140820291217088672166031037970223249) (23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1541311918498 : Int) * 23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000 ≤ (32580321579448184593067618690567395070006705562155218768802299218869906165964822282053307280973934196017130562200681683442998763435190282936518455384880167165505744683954031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1643378383196290856065180421965940879680833651812851359921185094951269531215239516022442469261474102593010991158164233884905444595950666898950228528177335733355292766765056 rfl
  have hInt114 : (32580321579448184593067618690567395070006705562155218768802299218869906165964822282053307280973934196017130562200681683442998763435190282936518455384880167165505744683954031 : Int) * 1099511627776 < ((1541311918498 : Int)+1) * 23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21598148515649559095873926056013098534974248992206855584877496277602289945701578217855092116259669137169256436479923584095824411089946160050555545465806664266644707233234943 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2))))) + ((q11EdgeS003G012082P01LogK : Rat) * L2.lo))) = N3.frac (1541311918498) 1099511627776 := root129_rdn_cert (1541311918498 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1541311918500 : Int)-1) * 23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000 < (32580321579468997095078994346992912373284378218458061635238587070455367130343592946932556724893728842532418897947378827772411193381028077140820291217088672166031037970223249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285439448969362969567117773674623913450297099505756306746591041806596413479772351541145661415534969667729140843145219299856210543264057446141396693194291979027526109364223 rfl
  have hInt118 : (32580321579468997095078994346992912373284378218458061635238587070455367130343592946932556724893728842532418897947378827772411193381028077140820291217088672166031037970223249 : Int) * 1099511627776 ≤ (1541311918500 : Int) * 23241526898845849951939106477979039414655082644019706944798681372553559476916817733877534585521143239762267427638087817980729855685896826949505773993984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21956087449876486982371988704304415501204785544513950638052090330746963063437045382336388924105608270094538286794942598680873645142632769503364377300789708020972473890635776 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2))))) + ((q11EdgeS003G012082P01LogUp - q11EdgeS003G012082P01LogDown) / q11EdgeS003G012082P01LogDown)) + ((q11EdgeS003G012082P01LogK : Rat) * L2.hi))) = N3.frac (1541311918500) 1099511627776 := root129_rup_cert (1541311918500 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G012082P01LogPositive.lo = N3.frac (770655959249) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G012082P01LogPositive.hi = N3.frac (385327979625) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1541311918498 : Int) * 549755813888 = (770655959249 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2))))) + ((q11EdgeS003G012082P01LogK : Rat) * L2.lo))) = q11EdgeS003G012082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1541311918500 : Int) * 274877906944 = (385327979625 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P01LogY * q11EdgeS003G012082P01LogP6) / ((1 : Rat) - (q11EdgeS003G012082P01LogY ^ 2))))) + ((q11EdgeS003G012082P01LogUp - q11EdgeS003G012082P01LogDown) / q11EdgeS003G012082P01LogDown)) + ((q11EdgeS003G012082P01LogK : Rat) * L2.hi))) = q11EdgeS003G012082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G012082P01LogValue : QI := ⟨((770655959249 : Rat) / 549755813888), ((385327979625 : Rat) / 274877906944)⟩
theorem q11EdgeS003G012082P01LogValue_exact : logI q11EdgeS003G012082P01LogArgument = q11EdgeS003G012082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082P01LogArgument q11EdgeS003G012082P01LogK q11EdgeS003G012082P01LogPositive q11EdgeS003G012082P01LogValue q11EdgeS003G012082P01LogK_exact q11EdgeS003G012082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P01LogArgument = N3.frac (26037254712224064656201245093749578751900929) (6409064794089607489162403347122174006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6409064794089607489162403347122174006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6409064794089607489162403347122174006249999 rfl
  have hInt7 : (0 : Int) * 6409064794089607489162403347122174006250000 < (26037254712224064656201245093749578751900929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26037254712224064656201245093749578751900928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P01LogPositive.lo = N3.frac (770655959249) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G012082P01LogPositive.hi = N3.frac (385327979625) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G012082P01LogValue.lo = N3.frac (770655959249) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G012082P01LogValue.hi = N3.frac (385327979625) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (770655959249 : Int) * 549755813888 = (770655959249 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G012082P01LogPositive.lo = q11EdgeS003G012082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (385327979625 : Int) * 274877906944 = (385327979625 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G012082P01LogPositive.hi = q11EdgeS003G012082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082P01AtanMagnitude : Rat := ((5061896809630670807423 : Rat) / 643782106675000000000)
def q11EdgeS003G012082P01AtanReduced : Rat := ((643782106675000000000 : Rat) / 5061896809630670807423)
def q11EdgeS003G012082P01AtanRatio : Rat := ((-2486768382930670807423 : Rat) / 20891369345197683229692)
def q11EdgeS003G012082P01AtanDown : Rat := ((-65439242097 : Rat) / 549755813888)
def q11EdgeS003G012082P01AtanUp : Rat := ((-130878484193 : Rat) / 1099511627776)
def q11EdgeS003G012082P01AtanIndex : Nat := 1
theorem q11EdgeS003G012082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082P01AtanArgument = q11EdgeS003G012082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082P01AtanArgument = N3.frac (5061896809630670807423) (643782106675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (643782106675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643782106674999999999 rfl
  have hInt5 : (0 : Int) * 643782106675000000000 ≤ (5061896809630670807423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5061896809630670807423 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082P01AtanMagnitude = N3.frac (5061896809630670807423) (643782106675000000000) := rfl
  have hInt8 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5061896809630670807423 : Int) * 643782106675000000000 = (5061896809630670807423 : Int) * 643782106675000000000 := rfl
  have hBridge11 : q11EdgeS003G012082P01AtanArgument = q11EdgeS003G012082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082P01AtanMagnitude = q11EdgeS003G012082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G012082P01AtanMagnitude = N3.frac (5061896809630670807423) (643782106675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (643782106675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643782106674999999999 rfl
  have hInt5 : (1 : Int) * 643782106675000000000 < (5061896809630670807423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4418114702955670807422 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (643782106675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5061896809630670807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5061896809630670807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 643782106675000000000 * (5061896809630670807423 : Int) = (643782106675000000000 : Int) * 1 * (5061896809630670807423 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082P01AtanMagnitude) = N3.frac (643782106675000000000) (5061896809630670807423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082P01AtanReduced = N3.frac (643782106675000000000) (5061896809630670807423) := rfl
  have hInt14 : (5061896809630670807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5061896809630670807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (643782106675000000000 : Int) * 5061896809630670807423 = (643782106675000000000 : Int) * 5061896809630670807423 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082P01AtanMagnitude) = q11EdgeS003G012082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082P01AtanIndex_exact : atIdx q11EdgeS003G012082P01AtanReduced = q11EdgeS003G012082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G012082P01AtanReduced = N3.frac (643782106675000000000) (5061896809630670807423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5061896809630670807423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5061896809630670807422 rfl
  have hInt12 : (1 : Int) * 5061896809630670807423 ≤ (643782106675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88360043769329192577 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5061896809630670807423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5061896809630670807422 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (643782106675000000000 : Int) * 8 < (3 : Int) * 5061896809630670807423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10035433575492012422268 rfl
  have hBridge25 : q11EdgeS003G012082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G012082P01AtanIndex]
theorem q11EdgeS003G012082P01AtanRatio_exact : (q11EdgeS003G012082P01AtanReduced - (q11EdgeS003G012082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082P01AtanReduced * ((q11EdgeS003G012082P01AtanIndex : Rat) / 4)) = q11EdgeS003G012082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G012082P01AtanReduced = N3.frac (643782106675000000000) (5061896809630670807423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G012082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G012082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5061896809630670807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20247587238522683229692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((643782106675000000000 : Int) * 4 - (1 : Int) * 5061896809630670807423) * (20247587238522683229692 : Int) = (-2486768382930670807423 : Int) * 5061896809630670807423 * 4 := rfl
  have hBridge16 : (q11EdgeS003G012082P01AtanReduced - ((q11EdgeS003G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2486768382930670807423) (20247587238522683229692) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5061896809630670807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5061896809630670807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643782106675000000000 : Int) * (1 : Int) * (5061896809630670807423 : Int) = (160945526668750000000 : Int) * 5061896809630670807423 * 4 := rfl
  have hBridge22 : (q11EdgeS003G012082P01AtanReduced * ((q11EdgeS003G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (160945526668750000000) (5061896809630670807423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5061896809630670807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5061896809630670807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5061896809630670807423 + (160945526668750000000 : Int) * 1) * (5061896809630670807423 : Int) = (5222842336299420807423 : Int) * 1 * 5061896809630670807423 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082P01AtanReduced * ((q11EdgeS003G012082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5222842336299420807423) (5061896809630670807423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20247587238522683229692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5061896809630670807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20891369345197683229692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5222842336299420807423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2486768382930670807423 : Int) * 5061896809630670807423 * (20891369345197683229692 : Int) = (-2486768382930670807423 : Int) * 20247587238522683229692 * (5222842336299420807423 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082P01AtanReduced - ((q11EdgeS003G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P01AtanReduced * ((q11EdgeS003G012082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2486768382930670807423) (20891369345197683229692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082P01AtanRatio = N3.frac (-2486768382930670807423) (20891369345197683229692) := rfl
  have hInt35 : (20891369345197683229692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20891369345197683229692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2486768382930670807423 : Int) * 20891369345197683229692 = (-2486768382930670807423 : Int) * 20891369345197683229692 := rfl
  have hBridge38 : ((q11EdgeS003G012082P01AtanReduced - ((q11EdgeS003G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P01AtanReduced * ((q11EdgeS003G012082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082P01AtanDown_exact : rdn q11EdgeS003G012082P01AtanRatio = q11EdgeS003G012082P01AtanDown := by
  have hBridge1 : q11EdgeS003G012082P01AtanRatio = N3.frac (-2486768382930670807423) (20891369345197683229692) := rfl
  have hInt2 : 0 < (20891369345197683229692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-130878484194 : Int) * 20891369345197683229692 ≤ (-2486768382930670807423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18477961557396339707000 rfl
  have hInt4 : (-2486768382930670807423 : Int) * 1099511627776 < ((-130878484194 : Int)+1) * 20891369345197683229692 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2413407787801343522691 rfl
  have hBridge5 : (rdn q11EdgeS003G012082P01AtanRatio) = N3.frac (-130878484194) 1099511627776 := root129_rdn_cert (-130878484194 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130878484194 : Int) * 549755813888 = (-65439242097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082P01AtanRatio) = q11EdgeS003G012082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082P01AtanUp_exact : rup q11EdgeS003G012082P01AtanRatio = q11EdgeS003G012082P01AtanUp := by
  have hBridge1 : q11EdgeS003G012082P01AtanRatio = N3.frac (-2486768382930670807423) (20891369345197683229692) := rfl
  have hInt2 : 0 < (20891369345197683229692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-130878484193 : Int)-1) * 20891369345197683229692 < (-2486768382930670807423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18477961557396339706999 rfl
  have hInt4 : (-2486768382930670807423 : Int) * 1099511627776 ≤ (-130878484193 : Int) * 20891369345197683229692 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2413407787801343522692 rfl
  have hBridge5 : (rup q11EdgeS003G012082P01AtanRatio) = N3.frac (-130878484193) 1099511627776 := root129_rup_cert (-130878484193 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P01AtanUp = N3.frac (-130878484193) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-130878484193 : Int) * 1099511627776 = (-130878484193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082P01AtanRatio) = q11EdgeS003G012082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082P01AtanH0 : Rat := ((966318651604917310185633857365345814528703580119521094830205506492789055268287035335204561341299262075843382231828405693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G012082P01AtanH1 : Rat := ((3185288522639717571431988366172078636722643236446204214067417293135333834913664905894591059305449 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G012082P01AtanH2 : Rat := ((2104458345303761214836795113652535968738886018422694206471076437742807293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G012082P01AtanH3 : Rat := ((993837764950279628400098895624609760298620885575 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G012082P01AtanH4 : Rat := ((3286005354284162237825303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G012082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P01AtanP1 : Rat := ((4282294406229776957409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G012082P01AtanP2 : Rat := ((18338045381626837994733319358264137399993281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G012082P01AtanP3 : Rat := ((78528909158928403796933130054753206346903665575416466125223168929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G012082P01AtanP4 : Rat := ((336283908418605402349302224640868386959321347847279376052280120620542406521618845144961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G012082P01AtanP5 : Rat := ((1440066699926080514103830124661738978270318923113911126747698311106042859966470053822243126606771470127966049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G012082P01AtanP6 : Rat := ((6166789573691229343827470031750788067237313838028539966538017353651172087550450500966554800165314724808552238573211864620871007041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G012082P01AtanH6_exact : hsum (-q11EdgeS003G012082P01AtanDown ^ 2) 6 0 = q11EdgeS003G012082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge8 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (-4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082P01AtanH5_exact : hsum (-q11EdgeS003G012082P01AtanDown ^ 2) 5 1 = q11EdgeS003G012082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge8 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (-4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4282294406229776957409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH6)) = q11EdgeS003G012082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P01AtanDown ^ 2) 5 0 q11EdgeS003G012082P01AtanH6 q11EdgeS003G012082P01AtanH5 q11EdgeS003G012082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bdc2f1141dd4792e : q11EdgeS003G012082P01AtanH4 = N3.frac (3286005354284162237825303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanH4_exact : hsum (-q11EdgeS003G012082P01AtanDown ^ 2) 4 2 = q11EdgeS003G012082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge8 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (-4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P01AtanH4 = N3.frac (3286005354284162237825303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bdc2f1141dd4792e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4282294406229776957409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4282294406229776957409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH5) = N3.frac (-4282294406229776957409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4282294406229776957409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3286005354284162237825303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH5)) = N3.frac (3286005354284162237825303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3286005354284162237825303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3286005354284162237825303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH5)) = q11EdgeS003G012082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P01AtanDown ^ 2) 4 1 q11EdgeS003G012082P01AtanH5 q11EdgeS003G012082P01AtanH4 q11EdgeS003G012082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_854cd088ca6641ed : q11EdgeS003G012082P01AtanH3 = N3.frac (993837764950279628400098895624609760298620885575) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanH3_exact : hsum (-q11EdgeS003G012082P01AtanDown ^ 2) 3 3 = q11EdgeS003G012082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge8 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (-4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P01AtanH3 = N3.frac (993837764950279628400098895624609760298620885575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_854cd088ca6641ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P01AtanH4 = N3.frac (3286005354284162237825303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bdc2f1141dd4792e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4282294406229776957409 : Int) * (3286005354284162237825303 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1563515816388018266419203838262116530690391103 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH4) = N3.frac (-1563515816388018266419203838262116530690391103) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1563515816388018266419203838262116530690391103 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993837764950279628400098895624609760298620885575 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH4)) = N3.frac (993837764950279628400098895624609760298620885575) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993837764950279628400098895624609760298620885575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993837764950279628400098895624609760298620885575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH4)) = q11EdgeS003G012082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P01AtanDown ^ 2) 3 2 q11EdgeS003G012082P01AtanH4 q11EdgeS003G012082P01AtanH3 q11EdgeS003G012082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_39b995956029ce0b : q11EdgeS003G012082P01AtanH2 = N3.frac (2104458345303761214836795113652535968738886018422694206471076437742807293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanH2_exact : hsum (-q11EdgeS003G012082P01AtanDown ^ 2) 2 4 = q11EdgeS003G012082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge8 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (-4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P01AtanH2 = N3.frac (2104458345303761214836795113652535968738886018422694206471076437742807293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_39b995956029ce0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P01AtanH3 = N3.frac (993837764950279628400098895624609760298620885575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_854cd088ca6641ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4282294406229776957409 : Int) * (993837764950279628400098895624609760298620885575 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4255905901546486338621938385757574123211109001156970503796204637475175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH3) = N3.frac (-4255905901546486338621938385757574123211109001156970503796204637475175) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4255905901546486338621938385757574123211109001156970503796204637475175 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2104458345303761214836795113652535968738886018422694206471076437742807293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH3)) = N3.frac (2104458345303761214836795113652535968738886018422694206471076437742807293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2104458345303761214836795113652535968738886018422694206471076437742807293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2104458345303761214836795113652535968738886018422694206471076437742807293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH3)) = q11EdgeS003G012082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P01AtanDown ^ 2) 2 3 q11EdgeS003G012082P01AtanH3 q11EdgeS003G012082P01AtanH2 q11EdgeS003G012082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_332d086966bb3e89 : q11EdgeS003G012082P01AtanH1 = N3.frac (3185288522639717571431988366172078636722643236446204214067417293135333834913664905894591059305449) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanH1_exact : hsum (-q11EdgeS003G012082P01AtanDown ^ 2) 1 5 = q11EdgeS003G012082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge8 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (-4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P01AtanH1 = N3.frac (3185288522639717571431988366172078636722643236446204214067417293135333834913664905894591059305449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_332d086966bb3e89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P01AtanH2 = N3.frac (2104458345303761214836795113652535968738886018422694206471076437742807293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_39b995956029ce0b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4282294406229776957409 : Int) * (2104458345303761214836795113652535968738886018422694206471076437742807293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-9011910200237869056633248873991449376360120543076871911916916626183766520375515429459755583837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH2) = N3.frac (-9011910200237869056633248873991449376360120543076871911916916626183766520375515429459755583837) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-9011910200237869056633248873991449376360120543076871911916916626183766520375515429459755583837 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3185288522639717571431988366172078636722643236446204214067417293135333834913664905894591059305449 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH2)) = N3.frac (3185288522639717571431988366172078636722643236446204214067417293135333834913664905894591059305449) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3185288522639717571431988366172078636722643236446204214067417293135333834913664905894591059305449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3185288522639717571431988366172078636722643236446204214067417293135333834913664905894591059305449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH2)) = q11EdgeS003G012082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P01AtanDown ^ 2) 1 4 q11EdgeS003G012082P01AtanH2 q11EdgeS003G012082P01AtanH1 q11EdgeS003G012082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_494443586ff85266 : q11EdgeS003G012082P01AtanH0 = N3.frac (966318651604917310185633857365345814528703580119521094830205506492789055268287035335204561341299262075843382231828405693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanH0_exact : hsum (-q11EdgeS003G012082P01AtanDown ^ 2) 0 6 = q11EdgeS003G012082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge8 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (-4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P01AtanH0 = N3.frac (966318651604917310185633857365345814528703580119521094830205506492789055268287035335204561341299262075843382231828405693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_494443586ff85266
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P01AtanH1 = N3.frac (3185288522639717571431988366172078636722643236446204214067417293135333834913664905894591059305449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_332d086966bb3e89
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4282294406229776957409 : Int) * (3185288522639717571431988366172078636722643236446204214067417293135333834913664905894591059305449 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4546781074242657604921690702192829628461195504747511068040442987825529181404234130042959179065059313631931449331540547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH1) = N3.frac (-4546781074242657604921690702192829628461195504747511068040442987825529181404234130042959179065059313631931449331540547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4546781074242657604921690702192829628461195504747511068040442987825529181404234130042959179065059313631931449331540547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966318651604917310185633857365345814528703580119521094830205506492789055268287035335204561341299262075843382231828405693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH1)) = N3.frac (966318651604917310185633857365345814528703580119521094830205506492789055268287035335204561341299262075843382231828405693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966318651604917310185633857365345814528703580119521094830205506492789055268287035335204561341299262075843382231828405693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966318651604917310185633857365345814528703580119521094830205506492789055268287035335204561341299262075843382231828405693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P01AtanDown ^ 2)) * q11EdgeS003G012082P01AtanH1)) = q11EdgeS003G012082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P01AtanDown ^ 2) 0 5 q11EdgeS003G012082P01AtanH1 q11EdgeS003G012082P01AtanH0 q11EdgeS003G012082P01AtanH1_exact hBridge33
theorem q11EdgeS003G012082P01AtanP0_exact : (q11EdgeS003G012082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G012082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a804510905eb5af1 : q11EdgeS003G012082P01AtanP1 = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanP1_exact : (q11EdgeS003G012082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G012082P01AtanP1 = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a804510905eb5af1
  have hBridge2 : q11EdgeS003G012082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge10 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4282294406229776957409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P01AtanP0 * (q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4282294406229776957409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4282294406229776957409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P01AtanP0 * (q11EdgeS003G012082P01AtanDown ^ 2)) = q11EdgeS003G012082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01AtanDown ^ 2) 0 q11EdgeS003G012082P01AtanP0 q11EdgeS003G012082P01AtanP1 q11EdgeS003G012082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e5ed8313622b0ead : q11EdgeS003G012082P01AtanP2 = N3.frac (18338045381626837994733319358264137399993281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanP2_exact : (q11EdgeS003G012082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G012082P01AtanP2 = N3.frac (18338045381626837994733319358264137399993281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e5ed8313622b0ead
  have hBridge2 : q11EdgeS003G012082P01AtanP1 = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a804510905eb5af1
  have hBridge3 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge10 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4282294406229776957409 : Int) * (4282294406229776957409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (18338045381626837994733319358264137399993281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P01AtanP1 * (q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (18338045381626837994733319358264137399993281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18338045381626837994733319358264137399993281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (18338045381626837994733319358264137399993281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P01AtanP1 * (q11EdgeS003G012082P01AtanDown ^ 2)) = q11EdgeS003G012082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01AtanDown ^ 2) 1 q11EdgeS003G012082P01AtanP1 q11EdgeS003G012082P01AtanP2 q11EdgeS003G012082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_11343a04507078cb : q11EdgeS003G012082P01AtanP3 = N3.frac (78528909158928403796933130054753206346903665575416466125223168929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanP3_exact : (q11EdgeS003G012082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G012082P01AtanP3 = N3.frac (78528909158928403796933130054753206346903665575416466125223168929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_11343a04507078cb
  have hBridge2 : q11EdgeS003G012082P01AtanP2 = N3.frac (18338045381626837994733319358264137399993281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e5ed8313622b0ead
  have hBridge3 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge10 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18338045381626837994733319358264137399993281 : Int) * (4282294406229776957409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (78528909158928403796933130054753206346903665575416466125223168929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P01AtanP2 * (q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (78528909158928403796933130054753206346903665575416466125223168929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78528909158928403796933130054753206346903665575416466125223168929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (78528909158928403796933130054753206346903665575416466125223168929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P01AtanP2 * (q11EdgeS003G012082P01AtanDown ^ 2)) = q11EdgeS003G012082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01AtanDown ^ 2) 2 q11EdgeS003G012082P01AtanP2 q11EdgeS003G012082P01AtanP3 q11EdgeS003G012082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dbb2c5e921831619 : q11EdgeS003G012082P01AtanP4 = N3.frac (336283908418605402349302224640868386959321347847279376052280120620542406521618845144961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanP4_exact : (q11EdgeS003G012082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G012082P01AtanP4 = N3.frac (336283908418605402349302224640868386959321347847279376052280120620542406521618845144961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dbb2c5e921831619
  have hBridge2 : q11EdgeS003G012082P01AtanP3 = N3.frac (78528909158928403796933130054753206346903665575416466125223168929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_11343a04507078cb
  have hBridge3 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge10 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78528909158928403796933130054753206346903665575416466125223168929 : Int) * (4282294406229776957409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (336283908418605402349302224640868386959321347847279376052280120620542406521618845144961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P01AtanP3 * (q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (336283908418605402349302224640868386959321347847279376052280120620542406521618845144961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (336283908418605402349302224640868386959321347847279376052280120620542406521618845144961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (336283908418605402349302224640868386959321347847279376052280120620542406521618845144961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P01AtanP3 * (q11EdgeS003G012082P01AtanDown ^ 2)) = q11EdgeS003G012082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01AtanDown ^ 2) 3 q11EdgeS003G012082P01AtanP3 q11EdgeS003G012082P01AtanP4 q11EdgeS003G012082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a647b40b7e931614 : q11EdgeS003G012082P01AtanP5 = N3.frac (1440066699926080514103830124661738978270318923113911126747698311106042859966470053822243126606771470127966049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanP5_exact : (q11EdgeS003G012082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G012082P01AtanP5 = N3.frac (1440066699926080514103830124661738978270318923113911126747698311106042859966470053822243126606771470127966049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a647b40b7e931614
  have hBridge2 : q11EdgeS003G012082P01AtanP4 = N3.frac (336283908418605402349302224640868386959321347847279376052280120620542406521618845144961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dbb2c5e921831619
  have hBridge3 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge10 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (336283908418605402349302224640868386959321347847279376052280120620542406521618845144961 : Int) * (4282294406229776957409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1440066699926080514103830124661738978270318923113911126747698311106042859966470053822243126606771470127966049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P01AtanP4 * (q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (1440066699926080514103830124661738978270318923113911126747698311106042859966470053822243126606771470127966049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1440066699926080514103830124661738978270318923113911126747698311106042859966470053822243126606771470127966049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1440066699926080514103830124661738978270318923113911126747698311106042859966470053822243126606771470127966049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P01AtanP4 * (q11EdgeS003G012082P01AtanDown ^ 2)) = q11EdgeS003G012082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01AtanDown ^ 2) 4 q11EdgeS003G012082P01AtanP4 q11EdgeS003G012082P01AtanP5 q11EdgeS003G012082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1e1403a4846d29fd : q11EdgeS003G012082P01AtanP6 = N3.frac (6166789573691229343827470031750788067237313838028539966538017353651172087550450500966554800165314724808552238573211864620871007041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanP6_exact : (q11EdgeS003G012082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G012082P01AtanP6 = N3.frac (6166789573691229343827470031750788067237313838028539966538017353651172087550450500966554800165314724808552238573211864620871007041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e1403a4846d29fd
  have hBridge2 : q11EdgeS003G012082P01AtanP5 = N3.frac (1440066699926080514103830124661738978270318923113911126747698311106042859966470053822243126606771470127966049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a647b40b7e931614
  have hBridge3 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-65439242097 : Int) * (-65439242097 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4282294406229776957409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P01AtanDown ^ 2) = (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanDown) := pow_two q11EdgeS003G012082P01AtanDown
  have hBridge10 : (q11EdgeS003G012082P01AtanDown ^ 2) = N3.frac (4282294406229776957409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1440066699926080514103830124661738978270318923113911126747698311106042859966470053822243126606771470127966049 : Int) * (4282294406229776957409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6166789573691229343827470031750788067237313838028539966538017353651172087550450500966554800165314724808552238573211864620871007041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P01AtanP5 * (q11EdgeS003G012082P01AtanDown ^ 2)) = N3.frac (6166789573691229343827470031750788067237313838028539966538017353651172087550450500966554800165314724808552238573211864620871007041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6166789573691229343827470031750788067237313838028539966538017353651172087550450500966554800165314724808552238573211864620871007041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6166789573691229343827470031750788067237313838028539966538017353651172087550450500966554800165314724808552238573211864620871007041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P01AtanP5 * (q11EdgeS003G012082P01AtanDown ^ 2)) = q11EdgeS003G012082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P01AtanDown ^ 2) 5 q11EdgeS003G012082P01AtanP5 q11EdgeS003G012082P01AtanP6 q11EdgeS003G012082P01AtanP5_exact hBridge19
def q11EdgeS003G012082P01AtanSeries : QI := ⟨((-248451508030141664279714476231369583514399098576939466145521711292837304968362833029660704488565923934559696695694755532723647986323369909365855864949803057 : Rat) / (5005 * 2 ^ 507)), ((-248451508027923661282568575478684469768761018925028009930819975312346445361603823814987019086863282166016237921887658370704108987369598443775898518755506127 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G012082P01AtanShifted : QI := ⟨((25299516880636480010457125359562916699445686422553451647679671531931545956583352597672773161316958020428959863607171355103316291477123140438156450638753087354492475930783 : Rat) / (477313995361328125 * 2 ^ 507)), ((25299516880848005260066121814828942471621339817887955055773493543997902392380868541084399949681370631648775602066036677263448422061146771855683385516283086745225124382561 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G012082P01AtanPositive : QI := ⟨((288846709498010731311832866735862768369977955075937003682938831850324704408084377398159929853105729947326333257496857940930849747694334122880424632856857974228691430144159 : Rat) / (477313995361328125 * 2 ^ 507)), ((288846709498222256562441821686766012773709761695918854122090044819449504402925098498878755716848889881983085446889021011292897640855166723743821463303977597168734947772257 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G012082P01AtanValue : QI := ⟨((1588017488343 : Rat) / 1099511627776), ((1588017488345 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_31c24c66946a1b35 : q11EdgeS003G012082P01AtanSeries.lo = N3.frac (-248451508030141664279714476231369583514399098576939466145521711292837304968362833029660704488565923934559696695694755532723647986323369909365855864949803057) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d68c47dc8511074 : q11EdgeS003G012082P01AtanSeries.hi = N3.frac (-248451508027923661282568575478684469768761018925028009930819975312346445361603823814987019086863282166016237921887658370704108987369598443775898518755506127) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanSeries_exact : atser q11EdgeS003G012082P01AtanRatio = q11EdgeS003G012082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082P01AtanRatio q11EdgeS003G012082P01AtanDown q11EdgeS003G012082P01AtanUp q11EdgeS003G012082P01AtanH0 q11EdgeS003G012082P01AtanP6 q11EdgeS003G012082P01AtanSeries
    q11EdgeS003G012082P01AtanDown_exact q11EdgeS003G012082P01AtanUp_exact q11EdgeS003G012082P01AtanH0_exact q11EdgeS003G012082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P01AtanDown = N3.frac (-65439242097) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G012082P01AtanUp = N3.frac (-130878484193) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082P01AtanH0 = N3.frac (966318651604917310185633857365345814528703580119521094830205506492789055268287035335204561341299262075843382231828405693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_494443586ff85266
  have hBridge7 : q11EdgeS003G012082P01AtanP6 = N3.frac (6166789573691229343827470031750788067237313838028539966538017353651172087550450500966554800165314724808552238573211864620871007041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1e1403a4846d29fd
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-65439242097 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65439242096 rfl
  have hBridge11 : q11EdgeS003G012082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-65439242097 : Int) * (966318651604917310185633857365345814528703580119521094830205506492789055268287035335204561341299262075843382231828405693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-63235160185220781456903738003530831335069493534991977120292313247644128372453348591786844836631969455508565865323927219105760058221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanH0) = N3.frac (-63235160185220781456903738003530831335069493534991977120292313247644128372453348591786844836631969455508565865323927219105760058221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G012082P01AtanDown) = N3.frac (65439242097) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-65439242097) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (65439242097 : Int) * (6166789573691229343827470031750788067237313838028539966538017353651172087550450500966554800165314724808552238573211864620871007041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (403550035874035778956276264006752097102481294198717872065721596559966317125022810034165312068035485898945781916063713067797966948764190604977 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G012082P01AtanDown) * q11EdgeS003G012082P01AtanP6) = N3.frac (403550035874035778956276264006752097102481294198717872065721596559966317125022810034165312068035485898945781916063713067797966948764190604977) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (403550035874035778956276264006752097102481294198717872065721596559966317125022810034165312068035485898945781916063713067797966948764190604977 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (403550035874035778956276264006752097102481294198717872065721596559966317125022810034165312068035485898945781916063713067797966948764190604977 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G012082P01AtanDown) * q11EdgeS003G012082P01AtanP6) / (13 : Rat)) = N3.frac (403550035874035778956276264006752097102481294198717872065721596559966317125022810034165312068035485898945781916063713067797966948764190604977) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-63235160185220781456903738003530831335069493534991977120292313247644128372453348591786844836631969455508565865323927219105760058221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (403550035874035778956276264006752097102481294198717872065721596559966317125022810034165312068035485898945781916063713067797966948764190604977 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-248451508030141664279714476231369583514399098576939466145521711292837304968362833029660704488565923934559696695694755532723647986323369909365855864949803057 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanH0) - (((-q11EdgeS003G012082P01AtanDown) * q11EdgeS003G012082P01AtanP6) / (13 : Rat))) = N3.frac (-248451508030141664279714476231369583514399098576939466145521711292837304968362833029660704488565923934559696695694755532723647986323369909365855864949803057) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-63235160185220781456903738003530831335069493534991977120292313247644128372453348591786844836631969455508565865323927219105760058221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (403550035874035778956276264006752097102481294198717872065721596559966317125022810034165312068035485898945781916063713067797966948764190604977 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-248451508029830930752091468681573250791113899462170555548988698531346699339011658965474436924839616644267309371552567280648278927261165474815307438183970767 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanH0) + (((-q11EdgeS003G012082P01AtanDown) * q11EdgeS003G012082P01AtanP6) / (13 : Rat))) = N3.frac (-248451508029830930752091468681573250791113899462170555548988698531346699339011658965474436924839616644267309371552567280648278927261165474815307438183970767) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-130878484193 : Int) * 549755813888 - (-65439242097 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G012082P01AtanUp - q11EdgeS003G012082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-248451508029830930752091468681573250791113899462170555548988698531346699339011658965474436924839616644267309371552567280648278927261165474815307438183970767 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-248451508027923661282568575478684469768761018925028009930819975312346445361603823814987019086863282166016237921887658370704108987369598443775898518755506127 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanH0) + (((-q11EdgeS003G012082P01AtanDown) * q11EdgeS003G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P01AtanUp - q11EdgeS003G012082P01AtanDown)) = N3.frac (-248451508027923661282568575478684469768761018925028009930819975312346445361603823814987019086863282166016237921887658370704108987369598443775898518755506127) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G012082P01AtanSeries.lo = N3.frac (-248451508030141664279714476231369583514399098576939466145521711292837304968362833029660704488565923934559696695694755532723647986323369909365855864949803057) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31c24c66946a1b35
  have hBridge53 : q11EdgeS003G012082P01AtanSeries.hi = N3.frac (-248451508027923661282568575478684469768761018925028009930819975312346445361603823814987019086863282166016237921887658370704108987369598443775898518755506127) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d68c47dc8511074
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-248451508030141664279714476231369583514399098576939466145521711292837304968362833029660704488565923934559696695694755532723647986323369909365855864949803057 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-248451508030141664279714476231369583514399098576939466145521711292837304968362833029660704488565923934559696695694755532723647986323369909365855864949803057 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanH0) - (((-q11EdgeS003G012082P01AtanDown) * q11EdgeS003G012082P01AtanP6) / (13 : Rat))) = q11EdgeS003G012082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-248451508027923661282568575478684469768761018925028009930819975312346445361603823814987019086863282166016237921887658370704108987369598443775898518755506127 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-248451508027923661282568575478684469768761018925028009930819975312346445361603823814987019086863282166016237921887658370704108987369598443775898518755506127 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G012082P01AtanDown * q11EdgeS003G012082P01AtanH0) + (((-q11EdgeS003G012082P01AtanDown) * q11EdgeS003G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P01AtanUp - q11EdgeS003G012082P01AtanDown)) = q11EdgeS003G012082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0621618b86b0732b : q11EdgeS003G012082P01AtanShifted.lo = N3.frac (25299516880636480010457125359562916699445686422553451647679671531931545956583352597672773161316958020428959863607171355103316291477123140438156450638753087354492475930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03c684a1921ec2fe : q11EdgeS003G012082P01AtanShifted.hi = N3.frac (25299516880848005260066121814828942471621339817887955055773493543997902392380868541084399949681370631648775602066036677263448422061146771855683385516283086745225124382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanShifted_exact : atanS q11EdgeS003G012082P01AtanReduced = q11EdgeS003G012082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082P01AtanReduced q11EdgeS003G012082P01AtanRatio q11EdgeS003G012082P01AtanIndex q11EdgeS003G012082P01AtanSeries q11EdgeS003G012082P01AtanShifted
    q11EdgeS003G012082P01AtanIndex_exact q11EdgeS003G012082P01AtanRatio_exact q11EdgeS003G012082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G012082P01AtanSeries.lo = N3.frac (-248451508030141664279714476231369583514399098576939466145521711292837304968362833029660704488565923934559696695694755532723647986323369909365855864949803057) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31c24c66946a1b35
  have hBridge9 : q11EdgeS003G012082P01AtanSeries.hi = N3.frac (-248451508027923661282568575478684469768761018925028009930819975312346445361603823814987019086863282166016237921887658370704108987369598443775898518755506127) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d68c47dc8511074
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-248451508030141664279714476231369583514399098576939466145521711292837304968362833029660704488565923934559696695694755532723647986323369909365855864949803057 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (25299516880636480010457125359562916699445686422553451647679671531931545956583352597672773161316958020428959863607171355103316291477123140438156450638753087354492475930783 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G012082P01AtanSeries.lo) = N3.frac (25299516880636480010457125359562916699445686422553451647679671531931545956583352597672773161316958020428959863607171355103316291477123140438156450638753087354492475930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-248451508027923661282568575478684469768761018925028009930819975312346445361603823814987019086863282166016237921887658370704108987369598443775898518755506127 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (25299516880848005260066121814828942471621339817887955055773493543997902392380868541084399949681370631648775602066036677263448422061146771855683385516283086745225124382561 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G012082P01AtanSeries.hi) = N3.frac (25299516880848005260066121814828942471621339817887955055773493543997902392380868541084399949681370631648775602066036677263448422061146771855683385516283086745225124382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G012082P01AtanShifted.lo = N3.frac (25299516880636480010457125359562916699445686422553451647679671531931545956583352597672773161316958020428959863607171355103316291477123140438156450638753087354492475930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0621618b86b0732b
  have hBridge21 : q11EdgeS003G012082P01AtanShifted.hi = N3.frac (25299516880848005260066121814828942471621339817887955055773493543997902392380868541084399949681370631648775602066036677263448422061146771855683385516283086745225124382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03c684a1921ec2fe
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (25299516880636480010457125359562916699445686422553451647679671531931545956583352597672773161316958020428959863607171355103316291477123140438156450638753087354492475930783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (25299516880636480010457125359562916699445686422553451647679671531931545956583352597672773161316958020428959863607171355103316291477123140438156450638753087354492475930783 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G012082P01AtanSeries.lo) = q11EdgeS003G012082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (25299516880848005260066121814828942471621339817887955055773493543997902392380868541084399949681370631648775602066036677263448422061146771855683385516283086745225124382561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (25299516880848005260066121814828942471621339817887955055773493543997902392380868541084399949681370631648775602066036677263448422061146771855683385516283086745225124382561 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G012082P01AtanSeries.hi) = q11EdgeS003G012082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G012082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7041f1145281cd37 : q11EdgeS003G012082P01AtanPositive.lo = N3.frac (288846709498010731311832866735862768369977955075937003682938831850324704408084377398159929853105729947326333257496857940930849747694334122880424632856857974228691430144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80e96e7ca29c961a : q11EdgeS003G012082P01AtanPositive.hi = N3.frac (288846709498222256562441821686766012773709761695918854122090044819449504402925098498878755716848889881983085446889021011292897640855166723743821463303977597168734947772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P01AtanPositive_exact : atanP q11EdgeS003G012082P01AtanMagnitude = q11EdgeS003G012082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082P01AtanMagnitude q11EdgeS003G012082P01AtanReduced q11EdgeS003G012082P01AtanShifted q11EdgeS003G012082P01AtanPositive
    q11EdgeS003G012082P01AtanReduced_exact q11EdgeS003G012082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P01AtanMagnitude = N3.frac (5061896809630670807423) (643782106675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (643782106675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643782106674999999999 rfl
  have hInt7 : (1 : Int) * 643782106675000000000 < (5061896809630670807423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4418114702955670807422 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082P01AtanShifted.lo = N3.frac (25299516880636480010457125359562916699445686422553451647679671531931545956583352597672773161316958020428959863607171355103316291477123140438156450638753087354492475930783) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0621618b86b0732b
  have hBridge24 : q11EdgeS003G012082P01AtanShifted.hi = N3.frac (25299516880848005260066121814828942471621339817887955055773493543997902392380868541084399949681370631648775602066036677263448422061146771855683385516283086745225124382561) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03c684a1921ec2fe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (25299516880848005260066121814828942471621339817887955055773493543997902392380868541084399949681370631648775602066036677263448422061146771855683385516283086745225124382561 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (288846709498010731311832866735862768369977955075937003682938831850324704408084377398159929853105729947326333257496857940930849747694334122880424632856857974228691430144159 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P01AtanShifted.hi) = N3.frac (288846709498010731311832866735862768369977955075937003682938831850324704408084377398159929853105729947326333257496857940930849747694334122880424632856857974228691430144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (25299516880636480010457125359562916699445686422553451647679671531931545956583352597672773161316958020428959863607171355103316291477123140438156450638753087354492475930783 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (288846709498222256562441821686766012773709761695918854122090044819449504402925098498878755716848889881983085446889021011292897640855166723743821463303977597168734947772257 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P01AtanShifted.lo) = N3.frac (288846709498222256562441821686766012773709761695918854122090044819449504402925098498878755716848889881983085446889021011292897640855166723743821463303977597168734947772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082P01AtanPositive.lo = N3.frac (288846709498010731311832866735862768369977955075937003682938831850324704408084377398159929853105729947326333257496857940930849747694334122880424632856857974228691430144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7041f1145281cd37
  have hBridge46 : q11EdgeS003G012082P01AtanPositive.hi = N3.frac (288846709498222256562441821686766012773709761695918854122090044819449504402925098498878755716848889881983085446889021011292897640855166723743821463303977597168734947772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80e96e7ca29c961a
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (288846709498010731311832866735862768369977955075937003682938831850324704408084377398159929853105729947326333257496857940930849747694334122880424632856857974228691430144159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (288846709498010731311832866735862768369977955075937003682938831850324704408084377398159929853105729947326333257496857940930849747694334122880424632856857974228691430144159 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P01AtanShifted.hi) = q11EdgeS003G012082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (288846709498222256562441821686766012773709761695918854122090044819449504402925098498878755716848889881983085446889021011292897640855166723743821463303977597168734947772257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (288846709498222256562441821686766012773709761695918854122090044819449504402925098498878755716848889881983085446889021011292897640855166723743821463303977597168734947772257 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P01AtanShifted.lo) = q11EdgeS003G012082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082P01AtanValue_exact : atanI q11EdgeS003G012082P01AtanArgument = q11EdgeS003G012082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082P01AtanArgument q11EdgeS003G012082P01AtanMagnitude q11EdgeS003G012082P01AtanPositive q11EdgeS003G012082P01AtanValue
    q11EdgeS003G012082P01AtanMagnitude_exact q11EdgeS003G012082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P01AtanArgument = N3.frac (5061896809630670807423) (643782106675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (643782106675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643782106674999999999 rfl
  have hInt7 : (0 : Int) * 643782106675000000000 ≤ (5061896809630670807423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5061896809630670807423 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P01AtanPositive.lo = N3.frac (288846709498010731311832866735862768369977955075937003682938831850324704408084377398159929853105729947326333257496857940930849747694334122880424632856857974228691430144159) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7041f1145281cd37
  have hBridge10 : q11EdgeS003G012082P01AtanPositive.hi = N3.frac (288846709498222256562441821686766012773709761695918854122090044819449504402925098498878755716848889881983085446889021011292897640855166723743821463303977597168734947772257) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_80e96e7ca29c961a
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1588017488343 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (288846709498010731311832866735862768369977955075937003682938831850324704408084377398159929853105729947326333257496857940930849747694334122880424632856857974228691430144159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 87048099756334080536901450616906971869194989336886381701971946828845165814791906846268038260664677402676174009402251307192742338370598300542362121482372440225656428560384 rfl
  have hInt13 : (288846709498010731311832866735862768369977955075937003682938831850324704408084377398159929853105729947326333257496857940930849747694334122880424632856857974228691430144159 : Int) * 1099511627776 < ((1588017488343 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 112943599371109645774329194312562434342283202074802330106669084632594649260957557841119251925994872237706978505959542581981236775547326409319811713781627559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G012082P01AtanPositive.lo) = N3.frac (1588017488343) 1099511627776 := root129_rdn_cert (1588017488343 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1588017488345 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (288846709498222256562441821686766012773709761695918854122090044819449504402925098498878755716848889881983085446889021011292897640855166723743821463303977597168734947772257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 119630873241668747535551221514158791339213821852928281380581787785163010040029111290611708214356523350322079005449758080157153967213825652231762795616971359772639003410431 rfl
  have hInt17 : (288846709498222256562441821686766012773709761695918854122090044819449504402925098498878755716848889881983085446889021011292897640855166723743821463303977597168734947772257 : Int) * 1099511627776 ≤ (1588017488345 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80360825885774978775679423415310614872264369558760430428059243676276805035720353396775581972303026290061073509912035809016825146704099057630411039647028640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G012082P01AtanPositive.hi) = N3.frac (1588017488345) 1099511627776 := root129_rup_cert (1588017488345 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082P01AtanValue.lo = N3.frac (1588017488343) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G012082P01AtanValue.hi = N3.frac (1588017488345) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1588017488343 : Int) * 1099511627776 = (1588017488343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082P01AtanPositive.lo) = q11EdgeS003G012082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1588017488345 : Int) * 1099511627776 = (1588017488345 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082P01AtanPositive.hi) = q11EdgeS003G012082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082P01 : EV := ⟨⟨((-253710260851 : Rat) / 1099511627776), ((-15856891303 : Rat) / 68719476736)⟩, ⟨((770655959249 : Rat) / 1099511627776), ((385327979625 : Rat) / 549755813888)⟩, ⟨((1588017488343 : Rat) / 1099511627776), ((1588017488345 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G012082P01AtU_exact : edge q11EdgeS003G012082P01U q11EdgeS003G012082Y = q11EdgeS003G012082P01 := by
  refine q11Edge082_exact q11EdgeS003G012082P01U q11EdgeS003G012082Y q11EdgeS003G012082P01LogArgument q11EdgeS003G012082P01AtanArgument q11EdgeS003G012082P01LogValue q11EdgeS003G012082P01AtanValue q11EdgeS003G012082P01
    q11EdgeS003G012082P01LogArgument_exact q11EdgeS003G012082P01AtanArgument_exact q11EdgeS003G012082P01LogValue_exact q11EdgeS003G012082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P01U = N3.frac (5061896809630670807423) (2531613081434366322500) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (2531613081434366322500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2531613081434366322499 rfl
  have hInt18 : (0 : Int) * 2531613081434366322500 ≤ (5061896809630670807423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5061896809630670807423 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082P01LogValue.lo = N3.frac (770655959249) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G012082P01LogValue.hi = N3.frac (385327979625) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (770655959249 : Int) * (1099511627776 : Int) = (770655959249 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.lo) = N3.frac (770655959249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (385327979625 : Int) * (549755813888 : Int) = (385327979625 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.hi) = N3.frac (385327979625) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082P01AtanValue.lo = N3.frac (1588017488343) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G012082P01AtanValue.hi = N3.frac (1588017488345) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((770655959249 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-328855668527 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.lo) - (1 : Rat)) = N3.frac (-328855668527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2783538020066915360159049973760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5061896809630670807423 : Int) * (-328855668527 : Int) * (2783538020066915360159049973760000 : Int) = (-1664633459345782700338553539075921 : Int) * 2531613081434366322500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1664633459345782700338553539075921) (2783538020066915360159049973760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (1588017488343 : Int) * (8698556312709110500497031168 : Int) = (3194803887756871234342265625 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082P01AtanValue.lo) = N3.frac (3194803887756871234342265625) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2783538020066915360159049973760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2783538020066915360159049973760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1664633459345782700338553539075921 : Int) * 8698556312709110500497031168 + (3194803887756871234342265625 : Int) * 2783538020066915360159049973760000) * (2783538020066915360159049973760000 : Int) = (-642296215263583905349028539075921 : Int) * 2783538020066915360159049973760000 * 8698556312709110500497031168 := rfl
  have hBridge57 : ((q11EdgeS003G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P01AtanValue.lo)) = N3.frac (-642296215263583905349028539075921) (2783538020066915360159049973760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((385327979625 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-164427834263 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.hi) - (1 : Rat)) = N3.frac (-164427834263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2531613081434366322500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1391769010033457680079524986880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5061896809630670807423 : Int) * (-164427834263 : Int) * (1391769010033457680079524986880000 : Int) = (-832316729670360401764461434134249 : Int) * 2531613081434366322500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.hi) - (1 : Rat))) = N3.frac (-832316729670360401764461434134249) (1391769010033457680079524986880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (1588017488345 : Int) * (8698556312709110500497031168 : Int) = (3194803887760894872508984375 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082P01AtanValue.hi) = N3.frac (3194803887760894872508984375) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1391769010033457680079524986880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1391769010033457680079524986880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-832316729670360401764461434134249 : Int) * 8698556312709110500497031168 + (3194803887760894872508984375 : Int) * 1391769010033457680079524986880000) * (1391769010033457680079524986880000 : Int) = (-321148107628617222163023934134249 : Int) * 1391769010033457680079524986880000 * 8698556312709110500497031168 := rfl
  have hBridge77 : ((q11EdgeS003G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P01AtanValue.hi)) = N3.frac (-321148107628617222163023934134249) (1391769010033457680079524986880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2783538020066915360159049973760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-253710260851 : Int) * 2783538020066915360159049973760000 ≤ (-642296215263583905349028539075921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1025931835025699271349183713378304 rfl
  have hInt80 : (-642296215263583905349028539075921 : Int) * 1099511627776 < ((-253710260851 : Int)+1) * 2783538020066915360159049973760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1757606185041216088809866260381695 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P01AtanValue.lo))) = N3.frac (-253710260851) 1099511627776 := root129_rdn_cert (-253710260851 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1391769010033457680079524986880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-253710260848 : Int)-1) * 1391769010033457680079524986880000 < (-321148107628617222163023934134249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1220081009884806026942575359819775 rfl
  have hInt84 : (-321148107628617222163023934134249 : Int) * 1099511627776 ≤ (-253710260848 : Int) * 1391769010033457680079524986880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171688000148651653136949627060224 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P01AtanValue.hi))) = N3.frac (-253710260848) 1099511627776 := root129_rup_cert (-253710260848 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082P01.g.lo = N3.frac (-253710260851) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-253710260851 : Int) * 1099511627776 = (-253710260851 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P01AtanValue.lo))) = q11EdgeS003G012082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082P01.g.hi = N3.frac (-15856891303) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-253710260848 : Int) * 68719476736 = (-15856891303 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P01AtanValue.hi))) = q11EdgeS003G012082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082P01.l.lo = N3.frac (770655959249) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (770655959249 : Int) * 1099511627776 = (770655959249 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.lo) = q11EdgeS003G012082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082P01.l.hi = N3.frac (385327979625) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (385327979625 : Int) * 549755813888 = (385327979625 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P01LogValue.hi) = q11EdgeS003G012082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082P01.a.lo = N3.frac (1588017488343) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1588017488343 : Int) * 1099511627776 = (1588017488343 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G012082P01AtanValue.lo = q11EdgeS003G012082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082P01.a.hi = N3.frac (1588017488345) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1588017488345 : Int) * 1099511627776 = (1588017488345 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G012082P01AtanValue.hi = q11EdgeS003G012082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082P01_exact : edge (q11EdgeS003G012082X - pinnedEdge 1) q11EdgeS003G012082Y = q11EdgeS003G012082P01 := by
  rw [q11EdgeS003G012082P01U_exact]
  exact q11EdgeS003G012082P01AtU_exact

end Li2Lean.P0.Q11Data
end
