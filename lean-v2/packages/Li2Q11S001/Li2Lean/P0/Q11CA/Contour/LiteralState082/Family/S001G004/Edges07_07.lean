/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082P07U : Rat := ((49996614323752637467 : Rat) / 39108040445614305625)
def q11EdgeS001G004082P07LogArgument : Rat := ((2508990297386738497407285149088732176089 : Rat) / 1529438827495804376481559377650906640625)
def q11EdgeS001G004082P07AtanArgument : Rat := ((49996614323752637467 : Rat) / 3054317198437500000)
theorem q11EdgeS001G004082P07U_exact : q11EdgeS001G004082X - pinnedEdge 7 = q11EdgeS001G004082P07U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39108040445614305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 32 - (36 : Int) * 312864323564914445000) * (39108040445614305625 : Int) = (49996614323752637467 : Int) * 312864323564914445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G004082X - pinnedEdge 7) = N3.frac (49996614323752637467) (39108040445614305625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082P07U = N3.frac (49996614323752637467) (39108040445614305625) := rfl
  have hInt9 : (39108040445614305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39108040445614305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49996614323752637467 : Int) * 39108040445614305625 = (49996614323752637467 : Int) * 39108040445614305625 := rfl
  have hBridge12 : (q11EdgeS001G004082X - pinnedEdge 7) = q11EdgeS001G004082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082P07LogArgument_exact : q11EdgeS001G004082P07U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082P07LogArgument := by
  have hBridge1 : q11EdgeS001G004082P07U = N3.frac (49996614323752637467) (39108040445614305625) := rfl
  have hInt2 : (39108040445614305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39108040445614305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1529438827495804376481559377650906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49996614323752637467 : Int) * (49996614323752637467 : Int) * (1529438827495804376481559377650906640625 : Int) = (2499661443838067398654843742838732176089 : Int) * 39108040445614305625 * 39108040445614305625 := rfl
  have hBridge6 : (q11EdgeS001G004082P07U * q11EdgeS001G004082P07U) = N3.frac (2499661443838067398654843742838732176089) (1529438827495804376481559377650906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07U ^ 2) = (q11EdgeS001G004082P07U * q11EdgeS001G004082P07U) := pow_two q11EdgeS001G004082P07U
  have hBridge8 : (q11EdgeS001G004082P07U ^ 2) = N3.frac (2499661443838067398654843742838732176089) (1529438827495804376481559377650906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (1529438827495804376481559377650906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1529438827495804376481559377650906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2499661443838067398654843742838732176089 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 1529438827495804376481559377650906640625) * (1529438827495804376481559377650906640625 : Int) = (2508990297386738497407285149088732176089 : Int) * 1529438827495804376481559377650906640625 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082P07U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (2508990297386738497407285149088732176089) (1529438827495804376481559377650906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082P07LogArgument = N3.frac (2508990297386738497407285149088732176089) (1529438827495804376481559377650906640625) := rfl
  have hInt23 : (1529438827495804376481559377650906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1529438827495804376481559377650906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2508990297386738497407285149088732176089 : Int) * 1529438827495804376481559377650906640625 = (2508990297386738497407285149088732176089 : Int) * 1529438827495804376481559377650906640625 := rfl
  have hBridge26 : ((q11EdgeS001G004082P07U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082P07AtanArgument_exact : q11EdgeS001G004082P07U / q11EdgeS001G004082Y = q11EdgeS001G004082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G004082P07U = N3.frac (49996614323752637467) (39108040445614305625) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (39108040445614305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3054317198437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49996614323752637467 : Int) * 62572864712982889 * (3054317198437500000 : Int) = (49996614323752637467 : Int) * 39108040445614305625 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082P07U / q11EdgeS001G004082Y) = N3.frac (49996614323752637467) (3054317198437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082P07AtanArgument = N3.frac (49996614323752637467) (3054317198437500000) := rfl
  have hInt10 : (3054317198437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3054317198437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49996614323752637467 : Int) * 3054317198437500000 = (49996614323752637467 : Int) * 3054317198437500000 := rfl
  have hBridge13 : (q11EdgeS001G004082P07U / q11EdgeS001G004082Y) = q11EdgeS001G004082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082P07LogK : Int := 1
def q11EdgeS001G004082P07LogDown : Rat := ((225463741697 : Rat) / 274877906944)
def q11EdgeS001G004082P07LogUp : Rat := ((901854966789 : Rat) / 1099511627776)
def q11EdgeS001G004082P07LogY : Rat := ((-49414165247 : Rat) / 500341648641)
theorem q11EdgeS001G004082P07LogK_exact : logRed q11EdgeS001G004082P07LogArgument = q11EdgeS001G004082P07LogK := by
  have hBridge1 : q11EdgeS001G004082P07LogArgument = N3.frac (2508990297386738497407285149088732176089) (1529438827495804376481559377650906640625) := rfl
  have hInt2 : (1529438827495804376481559377650906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (244972700650562468744937342862423378059 : Int) * 2508990297386738497407285149088732176089 + (-401869050273325356039764144189525099762 : Int) * 1529438827495804376481559377650906640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082P07LogArgument.num = (2508990297386738497407285149088732176089 : Int) ∧ q11EdgeS001G004082P07LogArgument.den = (1529438827495804376481559377650906640625 : Nat) := N3.canonical hInt2 (244972700650562468744937342862423378059) (-401869050273325356039764144189525099762) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2508990297386738497407285149088732176089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2508990297386738497407285149088732176089 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2508990297386738497407285149088732176089 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1529438827495804376481559377650906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1529438827495804376481559377650906640625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1529438827495804376481559377650906640625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1529438827495804376481559377650906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1529438827495804376481559377650906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2508990297386738497407285149088732176089 : Int) * 1 * (1529438827495804376481559377650906640625 : Int) = (2508990297386738497407285149088732176089 : Int) * 1529438827495804376481559377650906640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082P07LogArgument / pow2z (0 : Int)) = N3.frac (2508990297386738497407285149088732176089) (1529438827495804376481559377650906640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (1529438827495804376481559377650906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1529438827495804376481559377650906640624 rfl
  have hInt41 : (4 : Int) * 1529438827495804376481559377650906640625 < (2508990297386738497407285149088732176089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1409215582176997986295617936662569965766 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G004082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G004082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2508990297386738497407285149088732176089 : Int) - (Nat.log2 1529438827495804376481559377650906640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G004082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G004082P07LogDown_exact : rdn (q11EdgeS001G004082P07LogArgument / pow2z q11EdgeS001G004082P07LogK) = q11EdgeS001G004082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P07LogArgument = N3.frac (2508990297386738497407285149088732176089) (1529438827495804376481559377650906640625) := rfl
  have hInt10 : (1529438827495804376481559377650906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3058877654991608752963118755301813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2508990297386738497407285149088732176089 : Int) * 1 * (3058877654991608752963118755301813281250 : Int) = (2508990297386738497407285149088732176089 : Int) * 1529438827495804376481559377650906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P07LogArgument / pow2z q11EdgeS001G004082P07LogK) = N3.frac (2508990297386738497407285149088732176089) (3058877654991608752963118755301813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3058877654991608752963118755301813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901854966788 : Int) * 3058877654991608752963118755301813281250 ≤ (2508990297386738497407285149088732176089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2870529957684888263926042313827002323064 rfl
  have hInt18 : (2508990297386738497407285149088732176089 : Int) * 1099511627776 < ((901854966788 : Int)+1) * 3058877654991608752963118755301813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188347697306720489037076441474810958185 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082P07LogArgument / pow2z q11EdgeS001G004082P07LogK)) = N3.frac (901854966788) 1099511627776 := root129_rdn_cert (901854966788 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P07LogDown = N3.frac (225463741697) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901854966788 : Int) * 274877906944 = (225463741697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082P07LogArgument / pow2z q11EdgeS001G004082P07LogK)) = q11EdgeS001G004082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P07LogUp_exact : rup (q11EdgeS001G004082P07LogArgument / pow2z q11EdgeS001G004082P07LogK) = q11EdgeS001G004082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G004082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P07LogArgument = N3.frac (2508990297386738497407285149088732176089) (1529438827495804376481559377650906640625) := rfl
  have hInt10 : (1529438827495804376481559377650906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3058877654991608752963118755301813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2508990297386738497407285149088732176089 : Int) * 1 * (3058877654991608752963118755301813281250 : Int) = (2508990297386738497407285149088732176089 : Int) * 1529438827495804376481559377650906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P07LogArgument / pow2z q11EdgeS001G004082P07LogK) = N3.frac (2508990297386738497407285149088732176089) (3058877654991608752963118755301813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3058877654991608752963118755301813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901854966789 : Int)-1) * 3058877654991608752963118755301813281250 < (2508990297386738497407285149088732176089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2870529957684888263926042313827002323063 rfl
  have hInt18 : (2508990297386738497407285149088732176089 : Int) * 1099511627776 ≤ (901854966789 : Int) * 3058877654991608752963118755301813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188347697306720489037076441474810958186 rfl
  have hBridge19 : (rup (q11EdgeS001G004082P07LogArgument / pow2z q11EdgeS001G004082P07LogK)) = N3.frac (901854966789) 1099511627776 := root129_rup_cert (901854966789 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P07LogUp = N3.frac (901854966789) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901854966789 : Int) * 1099511627776 = (901854966789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082P07LogArgument / pow2z q11EdgeS001G004082P07LogK)) = q11EdgeS001G004082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P07LogY_exact : logCoordinate q11EdgeS001G004082P07LogDown = q11EdgeS001G004082P07LogY := by
  have hBridge1 : q11EdgeS001G004082P07LogDown = N3.frac (225463741697) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225463741697 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49414165247 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082P07LogDown - (1 : Rat)) = N3.frac (-49414165247) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225463741697 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500341648641 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082P07LogDown + (1 : Rat)) = N3.frac (500341648641) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49414165247 : Int) * 274877906944 * (500341648641 : Int) = (-49414165247 : Int) * 274877906944 * (500341648641 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082P07LogDown - (1 : Rat)) / (q11EdgeS001G004082P07LogDown + (1 : Rat))) = N3.frac (-49414165247) (500341648641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082P07LogDown = ((q11EdgeS001G004082P07LogDown - (1 : Rat)) / (q11EdgeS001G004082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082P07LogDown = N3.frac (-49414165247) (500341648641) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt23 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49414165247 : Int) * 500341648641 = (-49414165247 : Int) * 500341648641 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082P07LogDown = q11EdgeS001G004082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082P07LogH0 : Rat := ((126597177878205191240437752975016971394627721504178152007790858293848054044496386443436771131106952790785663080375837444 : Rat) / 126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795)
def q11EdgeS001G004082P07LogH1 : Rat := ((169006489261795154617886590109089195696111807487467567946840921688417344280542398635589658367961 : Rat) / 504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195)
def q11EdgeS001G004082P07LogH2 : Rat := ((405515619565958363469189603831927345126575877473002047162803221580352544 : Rat) / 2013443309889767922788670932459432203699604429007831776194985602102199595)
def q11EdgeS001G004082P07LogH3 : Rat := ((231550840705452800418883629086270892428249889725 : Rat) / 1608555653473012379495151970782172640663592722799)
def q11EdgeS001G004082P07LogH4 : Rat := ((102805009502083454509436 : Rat) / 917919806337577622871897)
def q11EdgeS001G004082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P07LogP1 : Rat := ((2441759727057822571009 : Rat) / 250341765364793897146881)
def q11EdgeS001G004082P07LogP2 : Rat := ((5962190564681492179406091358804090847278081 : Rat) / 62670999485961521279031894965539193792088028161)
def q11EdgeS001G004082P07LogP3 : Rat := ((14558236805883405373234738047422322798774516595980310812991753729 : Rat) / 15689168648491698099651981291891679509347566979281806048272615081315841)
def q11EdgeS001G004082P07LogP4 : Rat := ((35547716329577010579454017637759041759614130847401712132156613124524378182726543042561 : Rat) / 3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921)
def q11EdgeS001G004082P07LogP5 : Rat := ((86798982122436863729638509457392126870046660395070967664511022427093065231000872072079772653154578331714049 : Rat) / 983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401)
def q11EdgeS001G004082P07LogP6 : Rat := ((211942258896178257262501855746494997129155472279431008085959560731445171845595661617254446909317546496595818661743611354985405441 : Rat) / 246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281)
theorem q11EdgeS001G004082P07LogH6_exact : hsum (q11EdgeS001G004082P07LogY ^ 2) 6 0 = q11EdgeS001G004082P07LogH6 := by
  have hBridge1 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt2 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge6 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge8 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082P07LogH5_exact : hsum (q11EdgeS001G004082P07LogY ^ 2) 5 1 = q11EdgeS001G004082P07LogH5 := by
  have hBridge1 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt2 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge6 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge8 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2441759727057822571009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250341765364793897146881 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH6)) = q11EdgeS001G004082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 5 0 q11EdgeS001G004082P07LogH6 q11EdgeS001G004082P07LogH5 q11EdgeS001G004082P07LogH6_exact hBridge32
theorem q11EdgeS001G004082P07LogH4_exact : hsum (q11EdgeS001G004082P07LogY ^ 2) 4 2 = q11EdgeS001G004082P07LogH4 := by
  have hBridge1 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt2 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge6 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge8 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P07LogH4 = N3.frac (102805009502083454509436) (917919806337577622871897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2753759419012732868615691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2441759727057822571009 : Int) * (1 : Int) * (2753759419012732868615691 : Int) = (2441759727057822571009 : Int) * 250341765364793897146881 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH5) = N3.frac (2441759727057822571009) (2753759419012732868615691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2753759419012732868615691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (917919806337577622871897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2753759419012732868615691 + (2441759727057822571009 : Int) * 9) * (917919806337577622871897 : Int) = (102805009502083454509436 : Int) * 9 * 2753759419012732868615691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH5)) = N3.frac (102805009502083454509436) (917919806337577622871897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (917919806337577622871897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (917919806337577622871897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102805009502083454509436 : Int) * 917919806337577622871897 = (102805009502083454509436 : Int) * 917919806337577622871897 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH5)) = q11EdgeS001G004082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 4 1 q11EdgeS001G004082P07LogH5 q11EdgeS001G004082P07LogH4 q11EdgeS001G004082P07LogH5_exact hBridge32
theorem q11EdgeS001G004082P07LogH3_exact : hsum (q11EdgeS001G004082P07LogY ^ 2) 3 3 = q11EdgeS001G004082P07LogH3 := by
  have hBridge1 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt2 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge6 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge8 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P07LogH3 = N3.frac (231550840705452800418883629086270892428249889725) (1608555653473012379495151970782172640663592722799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P07LogH4 = N3.frac (102805009502083454509436) (917919806337577622871897) := rfl
  have hInt19 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (917919806337577622871897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (229793664781858911356450281540310377237656103257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2441759727057822571009 : Int) * (102805009502083454509436 : Int) * (229793664781858911356450281540310377237656103257 : Int) = (251025131941984151776192506565787884370540924 : Int) * 250341765364793897146881 * 917919806337577622871897 := rfl
  have hBridge23 : ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH4) = N3.frac (251025131941984151776192506565787884370540924) (229793664781858911356450281540310377237656103257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229793664781858911356450281540310377237656103257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1608555653473012379495151970782172640663592722799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 229793664781858911356450281540310377237656103257 + (251025131941984151776192506565787884370540924 : Int) * 7) * (1608555653473012379495151970782172640663592722799 : Int) = (231550840705452800418883629086270892428249889725 : Int) * 7 * 229793664781858911356450281540310377237656103257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH4)) = N3.frac (231550840705452800418883629086270892428249889725) (1608555653473012379495151970782172640663592722799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1608555653473012379495151970782172640663592722799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1608555653473012379495151970782172640663592722799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231550840705452800418883629086270892428249889725 : Int) * 1608555653473012379495151970782172640663592722799 = (231550840705452800418883629086270892428249889725 : Int) * 1608555653473012379495151970782172640663592722799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH4)) = q11EdgeS001G004082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 3 2 q11EdgeS001G004082P07LogH4 q11EdgeS001G004082P07LogH3 q11EdgeS001G004082P07LogH4_exact hBridge32
theorem q11EdgeS001G004082P07LogH2_exact : hsum (q11EdgeS001G004082P07LogY ^ 2) 2 4 = q11EdgeS001G004082P07LogH2 := by
  have hBridge1 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt2 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge6 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge8 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P07LogH2 = N3.frac (405515619565958363469189603831927345126575877473002047162803221580352544) (2013443309889767922788670932459432203699604429007831776194985602102199595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P07LogH3 = N3.frac (231550840705452800418883629086270892428249889725) (1608555653473012379495151970782172640663592722799) := rfl
  have hInt19 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1608555653473012379495151970782172640663592722799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (402688661977953584557734186491886440739920885801566355238997120420439919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2441759727057822571009 : Int) * (231550840705452800418883629086270892428249889725 : Int) * (402688661977953584557734186491886440739920885801566355238997120420439919 : Int) = (565391517600955782291083468008180877330998334287138384761220231982525 : Int) * 250341765364793897146881 * 1608555653473012379495151970782172640663592722799 := rfl
  have hBridge23 : ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH3) = N3.frac (565391517600955782291083468008180877330998334287138384761220231982525) (402688661977953584557734186491886440739920885801566355238997120420439919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (402688661977953584557734186491886440739920885801566355238997120420439919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2013443309889767922788670932459432203699604429007831776194985602102199595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 402688661977953584557734186491886440739920885801566355238997120420439919 + (565391517600955782291083468008180877330998334287138384761220231982525 : Int) * 5) * (2013443309889767922788670932459432203699604429007831776194985602102199595 : Int) = (405515619565958363469189603831927345126575877473002047162803221580352544 : Int) * 5 * 402688661977953584557734186491886440739920885801566355238997120420439919 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH3)) = N3.frac (405515619565958363469189603831927345126575877473002047162803221580352544) (2013443309889767922788670932459432203699604429007831776194985602102199595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2013443309889767922788670932459432203699604429007831776194985602102199595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2013443309889767922788670932459432203699604429007831776194985602102199595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405515619565958363469189603831927345126575877473002047162803221580352544 : Int) * 2013443309889767922788670932459432203699604429007831776194985602102199595 = (405515619565958363469189603831927345126575877473002047162803221580352544 : Int) * 2013443309889767922788670932459432203699604429007831776194985602102199595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH3)) = q11EdgeS001G004082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 2 3 q11EdgeS001G004082P07LogH3 q11EdgeS001G004082P07LogH2 q11EdgeS001G004082P07LogH3_exact hBridge32
theorem q11EdgeS001G004082P07LogH1_exact : hsum (q11EdgeS001G004082P07LogY ^ 2) 1 5 = q11EdgeS001G004082P07LogH1 := by
  have hBridge1 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt2 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge6 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge8 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P07LogH1 = N3.frac (169006489261795154617886590109089195696111807487467567946840921688417344280542398635589658367961) (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P07LogH2 = N3.frac (405515619565958363469189603831927345126575877473002047162803221580352544) (2013443309889767922788670932459432203699604429007831776194985602102199595) := rfl
  have hInt19 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2013443309889767922788670932459432203699604429007831776194985602102199595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2441759727057822571009 : Int) * (405515619565958363469189603831927345126575877473002047162803221580352544 : Int) * (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 : Int) = (990171708549058307785506437194719715571358892438173212318896663233235692664519384174693796896 : Int) * 250341765364793897146881 * 2013443309889767922788670932459432203699604429007831776194985602102199595 := rfl
  have hBridge23 : ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH2) = N3.frac (990171708549058307785506437194719715571358892438173212318896663233235692664519384174693796896) (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 + (990171708549058307785506437194719715571358892438173212318896663233235692664519384174693796896 : Int) * 3) * (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 : Int) = (169006489261795154617886590109089195696111807487467567946840921688417344280542398635589658367961 : Int) * 3 * 504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH2)) = N3.frac (169006489261795154617886590109089195696111807487467567946840921688417344280542398635589658367961) (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169006489261795154617886590109089195696111807487467567946840921688417344280542398635589658367961 : Int) * 504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 = (169006489261795154617886590109089195696111807487467567946840921688417344280542398635589658367961 : Int) * 504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH2)) = q11EdgeS001G004082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 1 4 q11EdgeS001G004082P07LogH2 q11EdgeS001G004082P07LogH1 q11EdgeS001G004082P07LogH2_exact hBridge32
theorem q11EdgeS001G004082P07LogH0_exact : hsum (q11EdgeS001G004082P07LogY ^ 2) 0 6 = q11EdgeS001G004082P07LogH0 := by
  have hBridge1 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt2 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge6 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge8 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P07LogH0 = N3.frac (126597177878205191240437752975016971394627721504178152007790858293848054044496386443436771131106952790785663080375837444) (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P07LogH1 = N3.frac (169006489261795154617886590109089195696111807487467567946840921688417344280542398635589658367961) (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195) := rfl
  have hInt19 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2441759727057822571009 : Int) * (169006489261795154617886590109089195696111807487467567946840921688417344280542398635589658367961 : Int) * (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 : Int) = (412673239090881757996015495900435416319679229086528486804879670779529055164077738766851439562717284642214475973042649 : Int) * 250341765364793897146881 * 504048952659738288930303251015683427941621345785088184203566075075552325763633637754244893713195 := rfl
  have hBridge23 : ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH1) = N3.frac (412673239090881757996015495900435416319679229086528486804879670779529055164077738766851439562717284642214475973042649) (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 + (412673239090881757996015495900435416319679229086528486804879670779529055164077738766851439562717284642214475973042649 : Int) * 1) * (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 : Int) = (126597177878205191240437752975016971394627721504178152007790858293848054044496386443436771131106952790785663080375837444 : Int) * 1 * 126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH1)) = N3.frac (126597177878205191240437752975016971394627721504178152007790858293848054044496386443436771131106952790785663080375837444) (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126597177878205191240437752975016971394627721504178152007790858293848054044496386443436771131106952790785663080375837444 : Int) * 126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 = (126597177878205191240437752975016971394627721504178152007790858293848054044496386443436771131106952790785663080375837444 : Int) * 126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P07LogY ^ 2) * q11EdgeS001G004082P07LogH1)) = q11EdgeS001G004082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 0 5 q11EdgeS001G004082P07LogH1 q11EdgeS001G004082P07LogH0 q11EdgeS001G004082P07LogH1_exact hBridge32
theorem q11EdgeS001G004082P07LogP0_exact : (q11EdgeS001G004082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P07LogP0 := by
  have hBridge1 : q11EdgeS001G004082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082P07LogP1_exact : (q11EdgeS001G004082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P07LogP1 := by
  have hBridge1 : q11EdgeS001G004082P07LogP1 = N3.frac (2441759727057822571009) (250341765364793897146881) := rfl
  have hBridge2 : q11EdgeS001G004082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt4 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge8 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge10 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2441759727057822571009 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 1 * 250341765364793897146881 := rfl
  have hBridge15 : (q11EdgeS001G004082P07LogP0 * (q11EdgeS001G004082P07LogY ^ 2)) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2441759727057822571009 : Int) * 250341765364793897146881 = (2441759727057822571009 : Int) * 250341765364793897146881 := rfl
  have hBridge19 : (q11EdgeS001G004082P07LogP0 * (q11EdgeS001G004082P07LogY ^ 2)) = q11EdgeS001G004082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 0 q11EdgeS001G004082P07LogP0 q11EdgeS001G004082P07LogP1 q11EdgeS001G004082P07LogP0_exact hBridge19
theorem q11EdgeS001G004082P07LogP2_exact : (q11EdgeS001G004082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P07LogP2 := by
  have hBridge1 : q11EdgeS001G004082P07LogP2 = N3.frac (5962190564681492179406091358804090847278081) (62670999485961521279031894965539193792088028161) := rfl
  have hBridge2 : q11EdgeS001G004082P07LogP1 = N3.frac (2441759727057822571009) (250341765364793897146881) := rfl
  have hBridge3 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt4 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge8 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge10 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge9.trans hBridge8
  have hInt11 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62670999485961521279031894965539193792088028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2441759727057822571009 : Int) * (2441759727057822571009 : Int) * (62670999485961521279031894965539193792088028161 : Int) = (5962190564681492179406091358804090847278081 : Int) * 250341765364793897146881 * 250341765364793897146881 := rfl
  have hBridge15 : (q11EdgeS001G004082P07LogP1 * (q11EdgeS001G004082P07LogY ^ 2)) = N3.frac (5962190564681492179406091358804090847278081) (62670999485961521279031894965539193792088028161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62670999485961521279031894965539193792088028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62670999485961521279031894965539193792088028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5962190564681492179406091358804090847278081 : Int) * 62670999485961521279031894965539193792088028161 = (5962190564681492179406091358804090847278081 : Int) * 62670999485961521279031894965539193792088028161 := rfl
  have hBridge19 : (q11EdgeS001G004082P07LogP1 * (q11EdgeS001G004082P07LogY ^ 2)) = q11EdgeS001G004082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 1 q11EdgeS001G004082P07LogP1 q11EdgeS001G004082P07LogP2 q11EdgeS001G004082P07LogP1_exact hBridge19
theorem q11EdgeS001G004082P07LogP3_exact : (q11EdgeS001G004082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P07LogP3 := by
  have hBridge1 : q11EdgeS001G004082P07LogP3 = N3.frac (14558236805883405373234738047422322798774516595980310812991753729) (15689168648491698099651981291891679509347566979281806048272615081315841) := rfl
  have hBridge2 : q11EdgeS001G004082P07LogP2 = N3.frac (5962190564681492179406091358804090847278081) (62670999485961521279031894965539193792088028161) := rfl
  have hBridge3 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt4 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge8 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge10 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge9.trans hBridge8
  have hInt11 : (62670999485961521279031894965539193792088028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15689168648491698099651981291891679509347566979281806048272615081315841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5962190564681492179406091358804090847278081 : Int) * (2441759727057822571009 : Int) * (15689168648491698099651981291891679509347566979281806048272615081315841 : Int) = (14558236805883405373234738047422322798774516595980310812991753729 : Int) * 62670999485961521279031894965539193792088028161 * 250341765364793897146881 := rfl
  have hBridge15 : (q11EdgeS001G004082P07LogP2 * (q11EdgeS001G004082P07LogY ^ 2)) = N3.frac (14558236805883405373234738047422322798774516595980310812991753729) (15689168648491698099651981291891679509347566979281806048272615081315841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15689168648491698099651981291891679509347566979281806048272615081315841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15689168648491698099651981291891679509347566979281806048272615081315841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14558236805883405373234738047422322798774516595980310812991753729 : Int) * 15689168648491698099651981291891679509347566979281806048272615081315841 = (14558236805883405373234738047422322798774516595980310812991753729 : Int) * 15689168648491698099651981291891679509347566979281806048272615081315841 := rfl
  have hBridge19 : (q11EdgeS001G004082P07LogP2 * (q11EdgeS001G004082P07LogY ^ 2)) = q11EdgeS001G004082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 2 q11EdgeS001G004082P07LogP2 q11EdgeS001G004082P07LogP3 q11EdgeS001G004082P07LogP2_exact hBridge19
theorem q11EdgeS001G004082P07LogP4_exact : (q11EdgeS001G004082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P07LogP4 := by
  have hBridge1 : q11EdgeS001G004082P07LogP4 = N3.frac (35547716329577010579454017637759041759614130847401712132156613124524378182726543042561) (3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921) := rfl
  have hBridge2 : q11EdgeS001G004082P07LogP3 = N3.frac (14558236805883405373234738047422322798774516595980310812991753729) (15689168648491698099651981291891679509347566979281806048272615081315841) := rfl
  have hBridge3 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt4 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge8 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge10 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge9.trans hBridge8
  have hInt11 : (15689168648491698099651981291891679509347566979281806048272615081315841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14558236805883405373234738047422322798774516595980310812991753729 : Int) * (2441759727057822571009 : Int) * (3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921 : Int) = (35547716329577010579454017637759041759614130847401712132156613124524378182726543042561 : Int) * 15689168648491698099651981291891679509347566979281806048272615081315841 * 250341765364793897146881 := rfl
  have hBridge15 : (q11EdgeS001G004082P07LogP3 * (q11EdgeS001G004082P07LogY ^ 2)) = N3.frac (35547716329577010579454017637759041759614130847401712132156613124524378182726543042561) (3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35547716329577010579454017637759041759614130847401712132156613124524378182726543042561 : Int) * 3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921 = (35547716329577010579454017637759041759614130847401712132156613124524378182726543042561 : Int) * 3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921 := rfl
  have hBridge19 : (q11EdgeS001G004082P07LogP3 * (q11EdgeS001G004082P07LogY ^ 2)) = q11EdgeS001G004082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 3 q11EdgeS001G004082P07LogP3 q11EdgeS001G004082P07LogP4 q11EdgeS001G004082P07LogP3_exact hBridge19
theorem q11EdgeS001G004082P07LogP5_exact : (q11EdgeS001G004082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P07LogP5 := by
  have hBridge1 : q11EdgeS001G004082P07LogP5 = N3.frac (86798982122436863729638509457392126870046660395070967664511022427093065231000872072079772653154578331714049) (983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401) := rfl
  have hBridge2 : q11EdgeS001G004082P07LogP4 = N3.frac (35547716329577010579454017637759041759614130847401712132156613124524378182726543042561) (3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921) := rfl
  have hBridge3 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt4 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge8 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge10 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge9.trans hBridge8
  have hInt11 : (3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35547716329577010579454017637759041759614130847401712132156613124524378182726543042561 : Int) * (2441759727057822571009 : Int) * (983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401 : Int) = (86798982122436863729638509457392126870046660395070967664511022427093065231000872072079772653154578331714049 : Int) * 3927654176569389264391973384537792944999646850273414422365449935653654486469872501981129041921 * 250341765364793897146881 := rfl
  have hBridge15 : (q11EdgeS001G004082P07LogP4 * (q11EdgeS001G004082P07LogY ^ 2)) = N3.frac (86798982122436863729638509457392126870046660395070967664511022427093065231000872072079772653154578331714049) (983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86798982122436863729638509457392126870046660395070967664511022427093065231000872072079772653154578331714049 : Int) * 983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401 = (86798982122436863729638509457392126870046660395070967664511022427093065231000872072079772653154578331714049 : Int) * 983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401 := rfl
  have hBridge19 : (q11EdgeS001G004082P07LogP4 * (q11EdgeS001G004082P07LogY ^ 2)) = q11EdgeS001G004082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 4 q11EdgeS001G004082P07LogP4 q11EdgeS001G004082P07LogP5 q11EdgeS001G004082P07LogP4_exact hBridge19
theorem q11EdgeS001G004082P07LogP6_exact : (q11EdgeS001G004082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P07LogP6 := by
  have hBridge1 : q11EdgeS001G004082P07LogP6 = N3.frac (211942258896178257262501855746494997129155472279431008085959560731445171845595661617254446909317546496595818661743611354985405441) (246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281) := rfl
  have hBridge2 : q11EdgeS001G004082P07LogP5 = N3.frac (86798982122436863729638509457392126870046660395070967664511022427093065231000872072079772653154578331714049) (983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401) := rfl
  have hBridge3 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hInt4 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge8 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge10 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge9.trans hBridge8
  have hInt11 : (983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86798982122436863729638509457392126870046660395070967664511022427093065231000872072079772653154578331714049 : Int) * (2441759727057822571009 : Int) * (246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281 : Int) = (211942258896178257262501855746494997129155472279431008085959560731445171845595661617254446909317546496595818661743611354985405441 : Int) * 983255880304786827135909642694414566064737991753960702760929703556378116799992015880544828765279757190728170943398401 * 250341765364793897146881 := rfl
  have hBridge15 : (q11EdgeS001G004082P07LogP5 * (q11EdgeS001G004082P07LogY ^ 2)) = N3.frac (211942258896178257262501855746494997129155472279431008085959560731445171845595661617254446909317546496595818661743611354985405441) (246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (211942258896178257262501855746494997129155472279431008085959560731445171845595661617254446909317546496595818661743611354985405441 : Int) * 246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281 = (211942258896178257262501855746494997129155472279431008085959560731445171845595661617254446909317546496595818661743611354985405441 : Int) * 246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281 := rfl
  have hBridge19 : (q11EdgeS001G004082P07LogP5 * (q11EdgeS001G004082P07LogY ^ 2)) = q11EdgeS001G004082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07LogY ^ 2) 5 q11EdgeS001G004082P07LogP5 q11EdgeS001G004082P07LogP6 q11EdgeS001G004082P07LogP5_exact hBridge19
def q11EdgeS001G004082P07LogPositive : QI := ⟨((544235728451 : Rat) / 1099511627776), ((272117864227 : Rat) / 549755813888)⟩
theorem q11EdgeS001G004082P07LogPositive_exact : logPos q11EdgeS001G004082P07LogArgument q11EdgeS001G004082P07LogK = q11EdgeS001G004082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082P07LogArgument q11EdgeS001G004082P07LogK q11EdgeS001G004082P07LogDown q11EdgeS001G004082P07LogUp q11EdgeS001G004082P07LogY q11EdgeS001G004082P07LogH0 q11EdgeS001G004082P07LogP6 q11EdgeS001G004082P07LogPositive
    q11EdgeS001G004082P07LogDown_exact q11EdgeS001G004082P07LogUp_exact q11EdgeS001G004082P07LogY_exact q11EdgeS001G004082P07LogH0_exact q11EdgeS001G004082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P07LogDown = N3.frac (225463741697) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G004082P07LogUp = N3.frac (901854966789) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082P07LogY = N3.frac (-49414165247) (500341648641) := rfl
  have hBridge7 : q11EdgeS001G004082P07LogH0 = N3.frac (126597177878205191240437752975016971394627721504178152007790858293848054044496386443436771131106952790785663080375837444) (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795) := rfl
  have hBridge8 : q11EdgeS001G004082P07LogP6 = N3.frac (211942258896178257262501855746494997129155472279431008085959560731445171845595661617254446909317546496595818661743611354985405441) (246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225463741697 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225463741696 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500341648641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500341648640 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49414165247 : Int) * 1 < (0 : Int) * 500341648641 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49414165246 rfl
  have hBridge16 : q11EdgeS001G004082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082P07LogY) = N3.frac (49414165247) (500341648641) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49414165247) (500341648641))
  have hInt18 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49414165247 : Int) * (126597177878205191240437752975016971394627721504178152007790858293848054044496386443436771131106952790785663080375837444 : Int) * (63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595 : Int) = (-6255693867477484159728228034124854487123606278454554604240062303148168226064131130610355227268638067234510574412158674323826108668 : Int) * 500341648641 * 126184504639114309482441737479116535978308042275091623520985978623068524989332308704669919691544235506143448604402794795 := rfl
  have hBridge22 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0) = N3.frac (-6255693867477484159728228034124854487123606278454554604240062303148168226064131130610355227268638067234510574412158674323826108668) (63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6255693867477484159728228034124854487123606278454554604240062303148168226064131130610355227268638067234510574412158674323826108668 : Int) * (63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595 : Int) = (-12511387734954968319456456068249708974247212556909109208480124606296336452128262261220710454537276134469021148824317348647652217336 : Int) * 1 * 63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0)) = N3.frac (-12511387734954968319456456068249708974247212556909109208480124606296336452128262261220710454537276134469021148824317348647652217336) (63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123159103257790271238567979115451762767438921942333451995224613132714121827149889530059215145723721643351407766591919709617348941503433237853251400485121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49414165247 : Int) * (211942258896178257262501855746494997129155472279431008085959560731445171845595661617254446909317546496595818661743611354985405441 : Int) * (123159103257790271238567979115451762767438921942333451995224613132714121827149889530059215145723721643351407766591919709617348941503433237853251400485121 : Int) = (10472949803918208221137744556501460329198879108770131592695398914543163910698575992301306506022605666579391706320645208641794401734866908927 : Int) * 500341648641 * 246150012880814816722923856212860319265278227035160000243847485941062182652700201462498252810372366986932737863884628566573578600695997537281 := rfl
  have hBridge32 : ((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) = N3.frac (10472949803918208221137744556501460329198879108770131592695398914543163910698575992301306506022605666579391706320645208641794401734866908927) (123159103257790271238567979115451762767438921942333451995224613132714121827149889530059215145723721643351407766591919709617348941503433237853251400485121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500341648641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49414165247 : Int) * (-49414165247 : Int) * (250341765364793897146881 : Int) = (2441759727057822571009 : Int) * 500341648641 * 500341648641 := rfl
  have hBridge37 : (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) = N3.frac (2441759727057822571009) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082P07LogY ^ 2) = (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogY) := pow_two q11EdgeS001G004082P07LogY
  have hBridge39 : (q11EdgeS001G004082P07LogY ^ 2) = N3.frac (2441759727057822571009) (250341765364793897146881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250341765364793897146881 - (2441759727057822571009 : Int) * 1) * (250341765364793897146881 : Int) = (247900005637736074575872 : Int) * 1 * 250341765364793897146881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2)) = N3.frac (247900005637736074575872) (250341765364793897146881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (123159103257790271238567979115451762767438921942333451995224613132714121827149889530059215145723721643351407766591919709617348941503433237853251400485121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250341765364793897146881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (121957845697282072647169020713941462515471521530479215150665446401120283396926659056132838570895638693136514375410604026555860121210567156512449733066752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247900005637736074575872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10472949803918208221137744556501460329198879108770131592695398914543163910698575992301306506022605666579391706320645208641794401734866908927 : Int) * 250341765364793897146881 * (121957845697282072647169020713941462515471521530479215150665446401120283396926659056132838570895638693136514375410604026555860121210567156512449733066752 : Int) = (10472949803918208221137744556501460329198879108770131592695398914543163910698575992301306506022605666579391706320645208641794401734866908927 : Int) * 123159103257790271238567979115451762767438921942333451995224613132714121827149889530059215145723721643351407766591919709617348941503433237853251400485121 * (247900005637736074575872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2))) = N3.frac (10472949803918208221137744556501460329198879108770131592695398914543163910698575992301306506022605666579391706320645208641794401734866908927) (121957845697282072647169020713941462515471521530479215150665446401120283396926659056132838570895638693136514375410604026555860121210567156512449733066752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (121957845697282072647169020713941462515471521530479215150665446401120283396926659056132838570895638693136514375410604026555860121210567156512449733066752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (60978922848641036323584510356970731257735760765239607575332723200560141698463329528066419285447819346568257187705302013277930060605283578256224866533376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10472949803918208221137744556501460329198879108770131592695398914543163910698575992301306506022605666579391706320645208641794401734866908927 : Int) * (60978922848641036323584510356970731257735760765239607575332723200560141698463329528066419285447819346568257187705302013277930060605283578256224866533376 : Int) = (10472949803918208221137744556501460329198879108770131592695398914543163910698575992301306506022605666579391706320645208641794401734866908927 : Int) * 1 * 121957845697282072647169020713941462515471521530479215150665446401120283396926659056132838570895638693136514375410604026555860121210567156512449733066752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2)))) = N3.frac (10472949803918208221137744556501460329198879108770131592695398914543163910698575992301306506022605666579391706320645208641794401734866908927) (60978922848641036323584510356970731257735760765239607575332723200560141698463329528066419285447819346568257187705302013277930060605283578256224866533376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G004082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G004082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G004082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G004082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901854966789 : Int) * 274877906944 - (225463741697 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G004082P07LogUp - q11EdgeS001G004082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901854966788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225463741697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (901854966788 : Int) = (1 : Int) * 1099511627776 * (225463741697 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082P07LogUp - q11EdgeS001G004082P07LogDown) / q11EdgeS001G004082P07LogDown) = N3.frac (1) (901854966788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60978922848641036323584510356970731257735760765239607575332723200560141698463329528066419285447819346568257187705302013277930060605283578256224866533376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12511387734954968319456456068249708974247212556909109208480124606296336452128262261220710454537276134469021148824317348647652217336 : Int) * 60978922848641036323584510356970731257735760765239607575332723200560141698463329528066419285447819346568257187705302013277930060605283578256224866533376 - (10472949803918208221137744556501460329198879108770131592695398914543163910698575992301306506022605666579391706320645208641794401734866908927 : Int) * 63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595) * (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 : Int) = (-4652359635050890019806992005890001260072506941088609276305141405654002052862648241163183269841948009128271635177803944358644053287710642767182158608512383 : Int) * 63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595 * 60978922848641036323584510356970731257735760765239607575332723200560141698463329528066419285447819346568257187705302013277930060605283578256224866533376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2))))) = N3.frac (-4652359635050890019806992005890001260072506941088609276305141405654002052862648241163183269841948009128271635177803944358644053287710642767182158608512383) (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4652359635050890019806992005890001260072506941088609276305141405654002052862648241163183269841948009128271635177803944358644053287710642767182158608512383 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760) * (2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000 : Int) = (1108224603338673184242689999047129166842662912613509329041143353198560285787516300132309811928980786277947048426739867892234392261353252461228758353170237812391346903217 : Int) * 23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2))))) + ((q11EdgeS001G004082P07LogK : Rat) * L2.lo)) = N3.frac (1108224603338673184242689999047129166842662912613509329041143353198560285787516300132309811928980786277947048426739867892234392261353252461228758353170237812391346903217) (2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60978922848641036323584510356970731257735760765239607575332723200560141698463329528066419285447819346568257187705302013277930060605283578256224866533376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12511387734954968319456456068249708974247212556909109208480124606296336452128262261220710454537276134469021148824317348647652217336 : Int) * 60978922848641036323584510356970731257735760765239607575332723200560141698463329528066419285447819346568257187705302013277930060605283578256224866533376 + (10472949803918208221137744556501460329198879108770131592695398914543163910698575992301306506022605666579391706320645208641794401734866908927 : Int) * 63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595) * (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 : Int) = (-4652359635042825848457974985559725196764000816635126139391388404327626595698450004951945366327876003118634228814537812744777156477056461077846311088638593 : Int) * 63135363084082366340499198372529686919551637685668467361819417806110888907478634275101302794188312980323782158568144958958313623595 * 60978922848641036323584510356970731257735760765239607575332723200560141698463329528066419285447819346568257187705302013277930060605283578256224866533376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2))))) = N3.frac (-4652359635042825848457974985559725196764000816635126139391388404327626595698450004951945366327876003118634228814537812744777156477056461077846311088638593) (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901854966788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4652359635042825848457974985559725196764000816635126139391388404327626595698450004951945366327876003118634228814537812744777156477056461077846311088638593 : Int) * 901854966788 + (1 : Int) * 23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760) * (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 : Int) = (-4652359635016794073769921917245862612060874599344701185774442433586750647039089396618462815540966745910183135395411130902017623473589592030743740309523073 : Int) * 23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 * 901854966788 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2))))) + ((q11EdgeS001G004082P07LogUp - q11EdgeS001G004082P07LogDown) / q11EdgeS001G004082P07LogDown)) = N3.frac (-4652359635016794073769921917245862612060874599344701185774442433586750647039089396618462815540966745910183135395411130902017623473589592030743740309523073) (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4652359635016794073769921917245862612060874599344701185774442433586750647039089396618462815540966745910183135395411130902017623473589592030743740309523073 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760) * (2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000 : Int) = (1108224603341924827047841649851731355620225280837781277098787934035988250450074087357740883101207658253501902934881406884644595129947192434254120498815602972153600337743 : Int) * 23476885296726798984580036487433731534228267894617248916503098432215654553908381868305571424897410448428779017266541275112003073333034177628646573615349760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2))))) + ((q11EdgeS001G004082P07LogUp - q11EdgeS001G004082P07LogDown) / q11EdgeS001G004082P07LogDown)) + ((q11EdgeS001G004082P07LogK : Rat) * L2.hi)) = N3.frac (1108224603341924827047841649851731355620225280837781277098787934035988250450074087357740883101207658253501902934881406884644595129947192434254120498815602972153600337743) (2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544235728451 : Int) * 2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000 ≤ (1108224603338673184242689999047129166842662912613509329041143353198560285787516300132309811928980786277947048426739867892234392261353252461228758353170237812391346903217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031098438061001789165862115587187939603563378086891784810904110573757777892848300965363724218824705063080181107418911563706313620534054539981524163435136693220400955392 rfl
  have hInt115 : (1108224603338673184242689999047129166842662912613509329041143353198560285787516300132309811928980786277947048426739867892234392261353252461228758353170237812391346903217 : Int) * 1099511627776 < ((544235728451 : Int)+1) * 2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1207831815609385382062550177602216694321709362717518092632704977581574268034998785779476079943907462031034028760682330035567661115968991269635191612564863306779599044607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2))))) + ((q11EdgeS001G004082P07LogK : Rat) * L2.lo))) = N3.frac (544235728451) 1099511627776 := root129_rdn_cert (544235728451 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544235728454 : Int)-1) * 2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000 < (1108224603341924827047841649851731355620225280837781277098787934035988250450074087357740883101207658253501902934881406884644595129947192434254120498815602972153600337743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128457004358637821410730224158417743383766137833386586949324585534612877935529855338160564504435331900407143517933493923265932257877427011175529451548707650749299949567 rfl
  have hInt119 : (1108224603341924827047841649851731355620225280837781277098787934035988250450074087357740883101207658253501902934881406884644595129947192434254120498815602972153600337743 : Int) * 1099511627776 ≤ (544235728454 : Int) * 2238930253670387171228412293189404633925272740804409877443609088155332045927847086744839804162732167094114209868101241599273974736503045809616715776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2110473249311749349817682069030986890541506602971023290494284502620719167992317231406679239658296835193707066350167747676008042478625618798441186324451292349250700050432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2))))) + ((q11EdgeS001G004082P07LogUp - q11EdgeS001G004082P07LogDown) / q11EdgeS001G004082P07LogDown)) + ((q11EdgeS001G004082P07LogK : Rat) * L2.hi))) = N3.frac (544235728454) 1099511627776 := root129_rup_cert (544235728454 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082P07LogPositive.lo = N3.frac (544235728451) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G004082P07LogPositive.hi = N3.frac (272117864227) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544235728451 : Int) * 1099511627776 = (544235728451 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2))))) + ((q11EdgeS001G004082P07LogK : Rat) * L2.lo))) = q11EdgeS001G004082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544235728454 : Int) * 549755813888 = (272117864227 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082P07LogY * q11EdgeS001G004082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P07LogY) * q11EdgeS001G004082P07LogP6) / ((1 : Rat) - (q11EdgeS001G004082P07LogY ^ 2))))) + ((q11EdgeS001G004082P07LogUp - q11EdgeS001G004082P07LogDown) / q11EdgeS001G004082P07LogDown)) + ((q11EdgeS001G004082P07LogK : Rat) * L2.hi))) = q11EdgeS001G004082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082P07LogValue : QI := ⟨((544235728451 : Rat) / 1099511627776), ((272117864227 : Rat) / 549755813888)⟩
theorem q11EdgeS001G004082P07LogValue_exact : logI q11EdgeS001G004082P07LogArgument = q11EdgeS001G004082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082P07LogArgument q11EdgeS001G004082P07LogK q11EdgeS001G004082P07LogPositive q11EdgeS001G004082P07LogValue q11EdgeS001G004082P07LogK_exact q11EdgeS001G004082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P07LogArgument = N3.frac (2508990297386738497407285149088732176089) (1529438827495804376481559377650906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1529438827495804376481559377650906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1529438827495804376481559377650906640624 rfl
  have hInt7 : (0 : Int) * 1529438827495804376481559377650906640625 < (2508990297386738497407285149088732176089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2508990297386738497407285149088732176088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P07LogPositive.lo = N3.frac (544235728451) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G004082P07LogPositive.hi = N3.frac (272117864227) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G004082P07LogValue.lo = N3.frac (544235728451) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G004082P07LogValue.hi = N3.frac (272117864227) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544235728451 : Int) * 1099511627776 = (544235728451 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G004082P07LogPositive.lo = q11EdgeS001G004082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272117864227 : Int) * 549755813888 = (272117864227 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G004082P07LogPositive.hi = q11EdgeS001G004082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082P07AtanMagnitude : Rat := ((49996614323752637467 : Rat) / 3054317198437500000)
def q11EdgeS001G004082P07AtanReduced : Rat := ((3054317198437500000 : Rat) / 49996614323752637467)
def q11EdgeS001G004082P07AtanRatio : Rat := ((3054317198437500000 : Rat) / 49996614323752637467)
def q11EdgeS001G004082P07AtanDown : Rat := ((16792423447 : Rat) / 274877906944)
def q11EdgeS001G004082P07AtanUp : Rat := ((67169693789 : Rat) / 1099511627776)
def q11EdgeS001G004082P07AtanIndex : Nat := 0
theorem q11EdgeS001G004082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082P07AtanArgument = q11EdgeS001G004082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082P07AtanArgument = N3.frac (49996614323752637467) (3054317198437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3054317198437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3054317198437499999 rfl
  have hInt5 : (0 : Int) * 3054317198437500000 ≤ (49996614323752637467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49996614323752637467 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082P07AtanMagnitude = N3.frac (49996614323752637467) (3054317198437500000) := rfl
  have hInt8 : (3054317198437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3054317198437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49996614323752637467 : Int) * 3054317198437500000 = (49996614323752637467 : Int) * 3054317198437500000 := rfl
  have hBridge11 : q11EdgeS001G004082P07AtanArgument = q11EdgeS001G004082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082P07AtanMagnitude = q11EdgeS001G004082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G004082P07AtanMagnitude = N3.frac (49996614323752637467) (3054317198437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3054317198437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3054317198437499999 rfl
  have hInt5 : (1 : Int) * 3054317198437500000 < (49996614323752637467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46942297125315137466 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3054317198437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3054317198437500000 * (49996614323752637467 : Int) = (3054317198437500000 : Int) * 1 * (49996614323752637467 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082P07AtanMagnitude) = N3.frac (3054317198437500000) (49996614323752637467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082P07AtanReduced = N3.frac (3054317198437500000) (49996614323752637467) := rfl
  have hInt14 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3054317198437500000 : Int) * 49996614323752637467 = (3054317198437500000 : Int) * 49996614323752637467 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082P07AtanMagnitude) = q11EdgeS001G004082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082P07AtanIndex_exact : atIdx q11EdgeS001G004082P07AtanReduced = q11EdgeS001G004082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G004082P07AtanReduced = N3.frac (3054317198437500000) (49996614323752637467) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (49996614323752637467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49996614323752637466 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3054317198437500000 : Int) * 8 < (1 : Int) * 49996614323752637467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25562076736252637466 rfl
  have hBridge13 : q11EdgeS001G004082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082P07AtanIndex]
theorem q11EdgeS001G004082P07AtanRatio_exact : (q11EdgeS001G004082P07AtanReduced - (q11EdgeS001G004082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082P07AtanReduced * ((q11EdgeS001G004082P07AtanIndex : Rat) / 4)) = q11EdgeS001G004082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G004082P07AtanReduced = N3.frac (3054317198437500000) (49996614323752637467) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3054317198437500000 : Int) * 1 - (0 : Int) * 49996614323752637467) * (49996614323752637467 : Int) = (3054317198437500000 : Int) * 49996614323752637467 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082P07AtanReduced - ((q11EdgeS001G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3054317198437500000) (49996614323752637467) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3054317198437500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 49996614323752637467 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082P07AtanReduced * ((q11EdgeS001G004082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082P07AtanReduced * ((q11EdgeS001G004082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3054317198437500000 : Int) * 1 * (49996614323752637467 : Int) = (3054317198437500000 : Int) * 49996614323752637467 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P07AtanReduced - ((q11EdgeS001G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P07AtanReduced * ((q11EdgeS001G004082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3054317198437500000) (49996614323752637467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082P07AtanRatio = N3.frac (3054317198437500000) (49996614323752637467) := rfl
  have hInt35 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49996614323752637467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3054317198437500000 : Int) * 49996614323752637467 = (3054317198437500000 : Int) * 49996614323752637467 := rfl
  have hBridge38 : ((q11EdgeS001G004082P07AtanReduced - ((q11EdgeS001G004082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P07AtanReduced * ((q11EdgeS001G004082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082P07AtanDown_exact : rdn q11EdgeS001G004082P07AtanRatio = q11EdgeS001G004082P07AtanDown := by
  have hBridge1 : q11EdgeS001G004082P07AtanRatio = N3.frac (3054317198437500000) (49996614323752637467) := rfl
  have hInt2 : 0 < (49996614323752637467 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67169693788 : Int) * 49996614323752637467 ≤ (3054317198437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35048275084234045004 rfl
  have hInt4 : (3054317198437500000 : Int) * 1099511627776 < ((67169693788 : Int)+1) * 49996614323752637467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14948339239518592462 rfl
  have hBridge5 : (rdn q11EdgeS001G004082P07AtanRatio) = N3.frac (67169693788) 1099511627776 := root129_rdn_cert (67169693788 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67169693788 : Int) * 274877906944 = (16792423447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082P07AtanRatio) = q11EdgeS001G004082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082P07AtanUp_exact : rup q11EdgeS001G004082P07AtanRatio = q11EdgeS001G004082P07AtanUp := by
  have hBridge1 : q11EdgeS001G004082P07AtanRatio = N3.frac (3054317198437500000) (49996614323752637467) := rfl
  have hInt2 : 0 < (49996614323752637467 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67169693789 : Int)-1) * 49996614323752637467 < (3054317198437500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35048275084234045003 rfl
  have hInt4 : (3054317198437500000 : Int) * 1099511627776 ≤ (67169693789 : Int) * 49996614323752637467 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14948339239518592463 rfl
  have hBridge5 : (rup q11EdgeS001G004082P07AtanRatio) = N3.frac (67169693789) 1099511627776 := root129_rup_cert (67169693789 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P07AtanUp = N3.frac (67169693789) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67169693789 : Int) * 1099511627776 = (67169693789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082P07AtanRatio) = q11EdgeS001G004082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082P07AtanH0 : Rat := ((8522405492132929434228141659761438955272004968255284788465356685201650014212043641767212010793841924529359619936585813 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G004082P07AtanH1 : Rat := ((37560354446473241783957954726709936153444664001555196688467161564281811877712814771318479825403 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G004082P07AtanH2 : Rat := ((298137317676016273761857668764477539245045732075089031941949610285340853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G004082P07AtanH3 : Rat := ((563554516801214549333301531751716544884168438559 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G004082P07AtanH4 : Rat := ((828598631618047359354215 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G004082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P07AtanP1 : Rat := ((281985485223355361809 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G004082P07AtanP2 : Rat := ((79515813876651165104010302378829295752481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G004082P07AtanP3 : Rat := ((22422305358937492345625944440378448899658705472929060664398129 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G004082P07AtanP4 : Rat := ((6322764656466229989802482786275621395576036880125543639567367438844719028017655361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G004082P07AtanP5 : Rat := ((1782927859606711637274170553454622366082971450425275513422837658374223977337095035006265306196023508049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G004082P07AtanP6 : Rat := ((502759777609436987453704095676723247888985208129250510334717806391986000937674887115063578307201102035855668882353818700641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G004082P07AtanH6_exact : hsum (-q11EdgeS001G004082P07AtanDown ^ 2) 6 0 = q11EdgeS001G004082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge8 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (-281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082P07AtanH5_exact : hsum (-q11EdgeS001G004082P07AtanDown ^ 2) 5 1 = q11EdgeS001G004082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge8 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (-281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-281985485223355361809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH6)) = q11EdgeS001G004082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P07AtanDown ^ 2) 5 0 q11EdgeS001G004082P07AtanH6 q11EdgeS001G004082P07AtanH5 q11EdgeS001G004082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e52b094824cdd8a1 : q11EdgeS001G004082P07AtanH4 = N3.frac (828598631618047359354215) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanH4_exact : hsum (-q11EdgeS001G004082P07AtanDown ^ 2) 4 2 = q11EdgeS001G004082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge8 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (-281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P07AtanH4 = N3.frac (828598631618047359354215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e52b094824cdd8a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-281985485223355361809 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-281985485223355361809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH5) = N3.frac (-281985485223355361809) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-281985485223355361809 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828598631618047359354215 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH5)) = N3.frac (828598631618047359354215) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828598631618047359354215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828598631618047359354215 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH5)) = q11EdgeS001G004082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P07AtanDown ^ 2) 4 1 q11EdgeS001G004082P07AtanH5 q11EdgeS001G004082P07AtanH4 q11EdgeS001G004082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_25b2291e7aad902b : q11EdgeS001G004082P07AtanH3 = N3.frac (563554516801214549333301531751716544884168438559) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanH3_exact : hsum (-q11EdgeS001G004082P07AtanDown ^ 2) 3 3 = q11EdgeS001G004082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge8 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (-281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P07AtanH3 = N3.frac (563554516801214549333301531751716544884168438559) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_25b2291e7aad902b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P07AtanH4 = N3.frac (828598631618047359354215) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e52b094824cdd8a1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-281985485223355361809 : Int) * (828598631618047359354215 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-233652787192223366539958878611932731914174935 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH4) = N3.frac (-233652787192223366539958878611932731914174935) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-233652787192223366539958878611932731914174935 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563554516801214549333301531751716544884168438559 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH4)) = N3.frac (563554516801214549333301531751716544884168438559) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563554516801214549333301531751716544884168438559 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563554516801214549333301531751716544884168438559 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH4)) = q11EdgeS001G004082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P07AtanDown ^ 2) 3 2 q11EdgeS001G004082P07AtanH4 q11EdgeS001G004082P07AtanH3 q11EdgeS001G004082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1aa3d8e908ca63ad : q11EdgeS001G004082P07AtanH2 = N3.frac (298137317676016273761857668764477539245045732075089031941949610285340853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanH2_exact : hsum (-q11EdgeS001G004082P07AtanDown ^ 2) 2 4 = q11EdgeS001G004082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge8 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (-281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P07AtanH2 = N3.frac (298137317676016273761857668764477539245045732075089031941949610285340853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1aa3d8e908ca63ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P07AtanH3 = N3.frac (563554516801214549333301531751716544884168438559) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_25b2291e7aad902b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-281985485223355361809 : Int) * (563554516801214549333301531751716544884168438559 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-158914193870004056282038904079225132848585056408167145705444031593231 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH3) = N3.frac (-158914193870004056282038904079225132848585056408167145705444031593231) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-158914193870004056282038904079225132848585056408167145705444031593231 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298137317676016273761857668764477539245045732075089031941949610285340853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH3)) = N3.frac (298137317676016273761857668764477539245045732075089031941949610285340853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298137317676016273761857668764477539245045732075089031941949610285340853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298137317676016273761857668764477539245045732075089031941949610285340853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH3)) = q11EdgeS001G004082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P07AtanDown ^ 2) 2 3 q11EdgeS001G004082P07AtanH3 q11EdgeS001G004082P07AtanH2 q11EdgeS001G004082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5915f586533cc13e : q11EdgeS001G004082P07AtanH1 = N3.frac (37560354446473241783957954726709936153444664001555196688467161564281811877712814771318479825403) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanH1_exact : hsum (-q11EdgeS001G004082P07AtanDown ^ 2) 1 5 = q11EdgeS001G004082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge8 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (-281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P07AtanH1 = N3.frac (37560354446473241783957954726709936153444664001555196688467161564281811877712814771318479825403) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5915f586533cc13e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P07AtanH2 = N3.frac (298137317676016273761857668764477539245045732075089031941949610285340853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1aa3d8e908ca63ad
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-281985485223355361809 : Int) * (298137317676016273761857668764477539245045732075089031941949610285340853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-84070396188061090282921595095372262786471913391305223288713939787154541913647558950703683077 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH2) = N3.frac (-84070396188061090282921595095372262786471913391305223288713939787154541913647558950703683077) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-84070396188061090282921595095372262786471913391305223288713939787154541913647558950703683077 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37560354446473241783957954726709936153444664001555196688467161564281811877712814771318479825403 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH2)) = N3.frac (37560354446473241783957954726709936153444664001555196688467161564281811877712814771318479825403) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37560354446473241783957954726709936153444664001555196688467161564281811877712814771318479825403 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37560354446473241783957954726709936153444664001555196688467161564281811877712814771318479825403 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH2)) = q11EdgeS001G004082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P07AtanDown ^ 2) 1 4 q11EdgeS001G004082P07AtanH2 q11EdgeS001G004082P07AtanH1 q11EdgeS001G004082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1a48578d87e48d42 : q11EdgeS001G004082P07AtanH0 = N3.frac (8522405492132929434228141659761438955272004968255284788465356685201650014212043641767212010793841924529359619936585813) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanH0_exact : hsum (-q11EdgeS001G004082P07AtanDown ^ 2) 0 6 = q11EdgeS001G004082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge8 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (-281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P07AtanH0 = N3.frac (8522405492132929434228141659761438955272004968255284788465356685201650014212043641767212010793841924529359619936585813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1a48578d87e48d42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P07AtanH1 = N3.frac (37560354446473241783957954726709936153444664001555196688467161564281811877712814771318479825403) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5915f586533cc13e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-281985485223355361809 : Int) * (37560354446473241783957954726709936153444664001555196688467161564281811877712814771318479825403 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-10591474773749970181037961925912409390576067504888505562195605155314106927821031267190025029672618932825754214234027 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH1) = N3.frac (-10591474773749970181037961925912409390576067504888505562195605155314106927821031267190025029672618932825754214234027) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-10591474773749970181037961925912409390576067504888505562195605155314106927821031267190025029672618932825754214234027 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8522405492132929434228141659761438955272004968255284788465356685201650014212043641767212010793841924529359619936585813 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH1)) = N3.frac (8522405492132929434228141659761438955272004968255284788465356685201650014212043641767212010793841924529359619936585813) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8522405492132929434228141659761438955272004968255284788465356685201650014212043641767212010793841924529359619936585813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8522405492132929434228141659761438955272004968255284788465356685201650014212043641767212010793841924529359619936585813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P07AtanDown ^ 2)) * q11EdgeS001G004082P07AtanH1)) = q11EdgeS001G004082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P07AtanDown ^ 2) 0 5 q11EdgeS001G004082P07AtanH1 q11EdgeS001G004082P07AtanH0 q11EdgeS001G004082P07AtanH1_exact hBridge33
theorem q11EdgeS001G004082P07AtanP0_exact : (q11EdgeS001G004082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G004082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_abb9706d424c6659 : q11EdgeS001G004082P07AtanP1 = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanP1_exact : (q11EdgeS001G004082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G004082P07AtanP1 = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_abb9706d424c6659
  have hBridge2 : q11EdgeS001G004082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge10 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (281985485223355361809 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P07AtanP0 * (q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (281985485223355361809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (281985485223355361809 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P07AtanP0 * (q11EdgeS001G004082P07AtanDown ^ 2)) = q11EdgeS001G004082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07AtanDown ^ 2) 0 q11EdgeS001G004082P07AtanP0 q11EdgeS001G004082P07AtanP1 q11EdgeS001G004082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_618c4048b200e379 : q11EdgeS001G004082P07AtanP2 = N3.frac (79515813876651165104010302378829295752481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanP2_exact : (q11EdgeS001G004082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G004082P07AtanP2 = N3.frac (79515813876651165104010302378829295752481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_618c4048b200e379
  have hBridge2 : q11EdgeS001G004082P07AtanP1 = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_abb9706d424c6659
  have hBridge3 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge10 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (281985485223355361809 : Int) * (281985485223355361809 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (79515813876651165104010302378829295752481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P07AtanP1 * (q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (79515813876651165104010302378829295752481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79515813876651165104010302378829295752481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (79515813876651165104010302378829295752481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P07AtanP1 * (q11EdgeS001G004082P07AtanDown ^ 2)) = q11EdgeS001G004082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07AtanDown ^ 2) 1 q11EdgeS001G004082P07AtanP1 q11EdgeS001G004082P07AtanP2 q11EdgeS001G004082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4509b88bc8a7a744 : q11EdgeS001G004082P07AtanP3 = N3.frac (22422305358937492345625944440378448899658705472929060664398129) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanP3_exact : (q11EdgeS001G004082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G004082P07AtanP3 = N3.frac (22422305358937492345625944440378448899658705472929060664398129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4509b88bc8a7a744
  have hBridge2 : q11EdgeS001G004082P07AtanP2 = N3.frac (79515813876651165104010302378829295752481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_618c4048b200e379
  have hBridge3 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge10 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79515813876651165104010302378829295752481 : Int) * (281985485223355361809 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (22422305358937492345625944440378448899658705472929060664398129 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P07AtanP2 * (q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (22422305358937492345625944440378448899658705472929060664398129) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22422305358937492345625944440378448899658705472929060664398129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (22422305358937492345625944440378448899658705472929060664398129 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P07AtanP2 * (q11EdgeS001G004082P07AtanDown ^ 2)) = q11EdgeS001G004082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07AtanDown ^ 2) 2 q11EdgeS001G004082P07AtanP2 q11EdgeS001G004082P07AtanP3 q11EdgeS001G004082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b4ae31bead5ea6eb : q11EdgeS001G004082P07AtanP4 = N3.frac (6322764656466229989802482786275621395576036880125543639567367438844719028017655361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanP4_exact : (q11EdgeS001G004082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G004082P07AtanP4 = N3.frac (6322764656466229989802482786275621395576036880125543639567367438844719028017655361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b4ae31bead5ea6eb
  have hBridge2 : q11EdgeS001G004082P07AtanP3 = N3.frac (22422305358937492345625944440378448899658705472929060664398129) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4509b88bc8a7a744
  have hBridge3 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge10 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22422305358937492345625944440378448899658705472929060664398129 : Int) * (281985485223355361809 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6322764656466229989802482786275621395576036880125543639567367438844719028017655361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P07AtanP3 * (q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (6322764656466229989802482786275621395576036880125543639567367438844719028017655361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6322764656466229989802482786275621395576036880125543639567367438844719028017655361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6322764656466229989802482786275621395576036880125543639567367438844719028017655361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P07AtanP3 * (q11EdgeS001G004082P07AtanDown ^ 2)) = q11EdgeS001G004082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07AtanDown ^ 2) 3 q11EdgeS001G004082P07AtanP3 q11EdgeS001G004082P07AtanP4 q11EdgeS001G004082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a950991fa21ddddd : q11EdgeS001G004082P07AtanP5 = N3.frac (1782927859606711637274170553454622366082971450425275513422837658374223977337095035006265306196023508049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanP5_exact : (q11EdgeS001G004082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G004082P07AtanP5 = N3.frac (1782927859606711637274170553454622366082971450425275513422837658374223977337095035006265306196023508049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a950991fa21ddddd
  have hBridge2 : q11EdgeS001G004082P07AtanP4 = N3.frac (6322764656466229989802482786275621395576036880125543639567367438844719028017655361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b4ae31bead5ea6eb
  have hBridge3 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge10 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6322764656466229989802482786275621395576036880125543639567367438844719028017655361 : Int) * (281985485223355361809 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1782927859606711637274170553454622366082971450425275513422837658374223977337095035006265306196023508049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P07AtanP4 * (q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (1782927859606711637274170553454622366082971450425275513422837658374223977337095035006265306196023508049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1782927859606711637274170553454622366082971450425275513422837658374223977337095035006265306196023508049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1782927859606711637274170553454622366082971450425275513422837658374223977337095035006265306196023508049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P07AtanP4 * (q11EdgeS001G004082P07AtanDown ^ 2)) = q11EdgeS001G004082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07AtanDown ^ 2) 4 q11EdgeS001G004082P07AtanP4 q11EdgeS001G004082P07AtanP5 q11EdgeS001G004082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7392c0b494dd478b : q11EdgeS001G004082P07AtanP6 = N3.frac (502759777609436987453704095676723247888985208129250510334717806391986000937674887115063578307201102035855668882353818700641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanP6_exact : (q11EdgeS001G004082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G004082P07AtanP6 = N3.frac (502759777609436987453704095676723247888985208129250510334717806391986000937674887115063578307201102035855668882353818700641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7392c0b494dd478b
  have hBridge2 : q11EdgeS001G004082P07AtanP5 = N3.frac (1782927859606711637274170553454622366082971450425275513422837658374223977337095035006265306196023508049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a950991fa21ddddd
  have hBridge3 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16792423447 : Int) * (16792423447 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (281985485223355361809 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P07AtanDown ^ 2) = (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanDown) := pow_two q11EdgeS001G004082P07AtanDown
  have hBridge10 : (q11EdgeS001G004082P07AtanDown ^ 2) = N3.frac (281985485223355361809) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1782927859606711637274170553454622366082971450425275513422837658374223977337095035006265306196023508049 : Int) * (281985485223355361809 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (502759777609436987453704095676723247888985208129250510334717806391986000937674887115063578307201102035855668882353818700641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P07AtanP5 * (q11EdgeS001G004082P07AtanDown ^ 2)) = N3.frac (502759777609436987453704095676723247888985208129250510334717806391986000937674887115063578307201102035855668882353818700641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (502759777609436987453704095676723247888985208129250510334717806391986000937674887115063578307201102035855668882353818700641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (502759777609436987453704095676723247888985208129250510334717806391986000937674887115063578307201102035855668882353818700641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P07AtanP5 * (q11EdgeS001G004082P07AtanDown ^ 2)) = q11EdgeS001G004082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P07AtanDown ^ 2) 5 q11EdgeS001G004082P07AtanP5 q11EdgeS001G004082P07AtanP6 q11EdgeS001G004082P07AtanP5_exact hBridge19
def q11EdgeS001G004082P07AtanSeries : QI := ⟨((140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593 : Rat) / (45045 * 2 ^ 494)), ((140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G004082P07AtanShifted : QI := ⟨((140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593 : Rat) / (45045 * 2 ^ 494)), ((140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G004082P07AtanPositive : QI := ⟨((66345073744733039733559318287429724228208623631455811317285150289447096113367456960532249713734703132419436383903958791806031607896217924997107690249225655029669164813 : Rat) / (859165191650390625 * 2 ^ 494)), ((66345073744773007219748655632195758545227621863823989632866079876882635681236818807198150851881710044593526008409504974087326856689214464530195763218148507799293135091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G004082P07AtanValue : QI := ⟨((415005626481 : Rat) / 274877906944), ((830011252963 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_27d3083dce3ef2c1 : q11EdgeS001G004082P07AtanSeries.lo = N3.frac (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5c99175d38286e3 : q11EdgeS001G004082P07AtanSeries.hi = N3.frac (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanSeries_exact : atser q11EdgeS001G004082P07AtanRatio = q11EdgeS001G004082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082P07AtanRatio q11EdgeS001G004082P07AtanDown q11EdgeS001G004082P07AtanUp q11EdgeS001G004082P07AtanH0 q11EdgeS001G004082P07AtanP6 q11EdgeS001G004082P07AtanSeries
    q11EdgeS001G004082P07AtanDown_exact q11EdgeS001G004082P07AtanUp_exact q11EdgeS001G004082P07AtanH0_exact q11EdgeS001G004082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P07AtanDown = N3.frac (16792423447) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G004082P07AtanUp = N3.frac (67169693789) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082P07AtanH0 = N3.frac (8522405492132929434228141659761438955272004968255284788465356685201650014212043641767212010793841924529359619936585813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1a48578d87e48d42
  have hBridge7 : q11EdgeS001G004082P07AtanP6 = N3.frac (502759777609436987453704095676723247888985208129250510334717806391986000937674887115063578307201102035855668882353818700641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7392c0b494dd478b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16792423447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16792423447 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16792423447 : Int) * (8522405492132929434228141659761438955272004968255284788465356685201650014212043641767212010793841924529359619936585813 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (143111841810934578272129090354615483938968800491630534963488090747798385621742204879798999485874528216678422921718132259348757411 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanH0) = N3.frac (143111841810934578272129090354615483938968800491630534963488090747798385621742204879798999485874528216678422921718132259348757411) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16792423447 : Int) * (502759777609436987453704095676723247888985208129250510334717806391986000937674887115063578307201102035855668882353818700641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8442555077737215276586625483241738799980988462025801276281431110185192195041575760054071819261564354771142168847906549698631002329527 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanP6) = N3.frac (8442555077737215276586625483241738799980988462025801276281431110185192195041575760054071819261564354771142168847906549698631002329527) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8442555077737215276586625483241738799980988462025801276281431110185192195041575760054071819261564354771142168847906549698631002329527 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (8442555077737215276586625483241738799980988462025801276281431110185192195041575760054071819261564354771142168847906549698631002329527 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanP6) / (13 : Rat)) = N3.frac (8442555077737215276586625483241738799980988462025801276281431110185192195041575760054071819261564354771142168847906549698631002329527) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((143111841810934578272129090354615483938968800491630534963488090747798385621742204879798999485874528216678422921718132259348757411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (8442555077737215276586625483241738799980988462025801276281431110185192195041575760054071819261564354771142168847906549698631002329527 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanH0) - ((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanP6) / (13 : Rat))) = N3.frac (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((143111841810934578272129090354615483938968800491630534963488090747798385621742204879798999485874528216678422921718132259348757411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (8442555077737215276586625483241738799980988462025801276281431110185192195041575760054071819261564354771142168847906549698631002329527 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (140571925534497662903944242283346148660035420015995658672388045557608215167426024336825112931454785424519413069856860239469972312472881328928504081630703 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanH0) + ((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanP6) / (13 : Rat))) = N3.frac (140571925534497662903944242283346148660035420015995658672388045557608215167426024336825112931454785424519413069856860239469972312472881328928504081630703) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((67169693789 : Int) * 274877906944 - (16792423447 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G004082P07AtanUp - q11EdgeS001G004082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((140571925534497662903944242283346148660035420015995658672388045557608215167426024336825112931454785424519413069856860239469972312472881328928504081630703 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanH0) + ((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P07AtanUp - q11EdgeS001G004082P07AtanDown)) = N3.frac (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082P07AtanSeries.lo = N3.frac (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_27d3083dce3ef2c1
  have hBridge52 : q11EdgeS001G004082P07AtanSeries.hi = N3.frac (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5c99175d38286e3
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanH0) - ((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanP6) / (13 : Rat))) = q11EdgeS001G004082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanH0) + ((q11EdgeS001G004082P07AtanDown * q11EdgeS001G004082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P07AtanUp - q11EdgeS001G004082P07AtanDown)) = q11EdgeS001G004082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9d1696b768969a0 : q11EdgeS001G004082P07AtanShifted.lo = N3.frac (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a86cea0370411f7 : q11EdgeS001G004082P07AtanShifted.hi = N3.frac (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanShifted_exact : atanS q11EdgeS001G004082P07AtanReduced = q11EdgeS001G004082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082P07AtanReduced q11EdgeS001G004082P07AtanRatio q11EdgeS001G004082P07AtanIndex q11EdgeS001G004082P07AtanSeries q11EdgeS001G004082P07AtanShifted
    q11EdgeS001G004082P07AtanIndex_exact q11EdgeS001G004082P07AtanRatio_exact q11EdgeS001G004082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P07AtanSeries.lo = N3.frac (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_27d3083dce3ef2c1
  have hBridge5 : q11EdgeS001G004082P07AtanSeries.hi = N3.frac (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5c99175d38286e3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082P07AtanSeries.lo) = N3.frac (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082P07AtanSeries.hi) = N3.frac (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082P07AtanShifted.lo = N3.frac (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f9d1696b768969a0
  have hBridge17 : q11EdgeS001G004082P07AtanShifted.hi = N3.frac (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a86cea0370411f7
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082P07AtanSeries.lo) = q11EdgeS001G004082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082P07AtanSeries.hi) = q11EdgeS001G004082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5fcb40f6d920b7a0 : q11EdgeS001G004082P07AtanPositive.lo = N3.frac (66345073744733039733559318287429724228208623631455811317285150289447096113367456960532249713734703132419436383903958791806031607896217924997107690249225655029669164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ebb59017472525f6 : q11EdgeS001G004082P07AtanPositive.hi = N3.frac (66345073744773007219748655632195758545227621863823989632866079876882635681236818807198150851881710044593526008409504974087326856689214464530195763218148507799293135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P07AtanPositive_exact : atanP q11EdgeS001G004082P07AtanMagnitude = q11EdgeS001G004082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082P07AtanMagnitude q11EdgeS001G004082P07AtanReduced q11EdgeS001G004082P07AtanShifted q11EdgeS001G004082P07AtanPositive
    q11EdgeS001G004082P07AtanReduced_exact q11EdgeS001G004082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P07AtanMagnitude = N3.frac (49996614323752637467) (3054317198437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3054317198437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3054317198437499999 rfl
  have hInt7 : (1 : Int) * 3054317198437500000 < (49996614323752637467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46942297125315137466 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082P07AtanShifted.lo = N3.frac (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f9d1696b768969a0
  have hBridge24 : q11EdgeS001G004082P07AtanShifted.hi = N3.frac (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a86cea0370411f7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (140571925536593051725441561475972983279319590527993084278286301047232517632839905727741465536653395080801107777740671297758244951513909561271604701119983 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66345073744733039733559318287429724228208623631455811317285150289447096113367456960532249713734703132419436383903958791806031607896217924997107690249225655029669164813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P07AtanShifted.hi) = N3.frac (66345073744733039733559318287429724228208623631455811317285150289447096113367456960532249713734703132419436383903958791806031607896217924997107690249225655029669164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (140571925534497604397037553564444281914720821150745774804138003718805370537108430753443201293334768249801705587215881675454742196480491917415657938008593 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66345073744773007219748655632195758545227621863823989632866079876882635681236818807198150851881710044593526008409504974087326856689214464530195763218148507799293135091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P07AtanShifted.lo) = N3.frac (66345073744773007219748655632195758545227621863823989632866079876882635681236818807198150851881710044593526008409504974087326856689214464530195763218148507799293135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082P07AtanPositive.lo = N3.frac (66345073744733039733559318287429724228208623631455811317285150289447096113367456960532249713734703132419436383903958791806031607896217924997107690249225655029669164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fcb40f6d920b7a0
  have hBridge46 : q11EdgeS001G004082P07AtanPositive.hi = N3.frac (66345073744773007219748655632195758545227621863823989632866079876882635681236818807198150851881710044593526008409504974087326856689214464530195763218148507799293135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ebb59017472525f6
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66345073744733039733559318287429724228208623631455811317285150289447096113367456960532249713734703132419436383903958791806031607896217924997107690249225655029669164813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66345073744733039733559318287429724228208623631455811317285150289447096113367456960532249713734703132419436383903958791806031607896217924997107690249225655029669164813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P07AtanShifted.hi) = q11EdgeS001G004082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66345073744773007219748655632195758545227621863823989632866079876882635681236818807198150851881710044593526008409504974087326856689214464530195763218148507799293135091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66345073744773007219748655632195758545227621863823989632866079876882635681236818807198150851881710044593526008409504974087326856689214464530195763218148507799293135091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P07AtanShifted.lo) = q11EdgeS001G004082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082P07AtanValue_exact : atanI q11EdgeS001G004082P07AtanArgument = q11EdgeS001G004082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082P07AtanArgument q11EdgeS001G004082P07AtanMagnitude q11EdgeS001G004082P07AtanPositive q11EdgeS001G004082P07AtanValue
    q11EdgeS001G004082P07AtanMagnitude_exact q11EdgeS001G004082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P07AtanArgument = N3.frac (49996614323752637467) (3054317198437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3054317198437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3054317198437499999 rfl
  have hInt7 : (0 : Int) * 3054317198437500000 ≤ (49996614323752637467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49996614323752637467 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P07AtanPositive.lo = N3.frac (66345073744733039733559318287429724228208623631455811317285150289447096113367456960532249713734703132419436383903958791806031607896217924997107690249225655029669164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fcb40f6d920b7a0
  have hBridge10 : q11EdgeS001G004082P07AtanPositive.hi = N3.frac (66345073744773007219748655632195758545227621863823989632866079876882635681236818807198150851881710044593526008409504974087326856689214464530195763218148507799293135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ebb59017472525f6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1660022505924 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66345073744733039733559318287429724228208623631455811317285150289447096113367456960532249713734703132419436383903958791806031607896217924997107690249225655029669164813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15574826281049893706825407643920120338381852388738257512954569042069818243995558478051468811781103123339117049993860695840183118294805717584592710811384978296052645888 rfl
  have hInt13 : (66345073744733039733559318287429724228208623631455811317285150289447096113367456960532249713734703132419436383903958791806031607896217924997107690249225655029669164813 : Int) * 1099511627776 < ((1660022505924 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28368662296757565687732107111090247237382398653869125452811282597406703623234548508923277567123583076940384235119814719261521276853175786047232594788615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G004082P07AtanPositive.lo) = N3.frac (1660022505924) 1099511627776 := root129_rdn_cert (1660022505924 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1660022505926 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66345073744773007219748655632195758545227621863823989632866079876882635681236818807198150851881710044593526008409504974087326856689214464530195763218148507799293135091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15576053501395537590755998670744919150620032454344588291678945143490968522739730328983340819733171054065317784929533398781003173907626335984198315306226466087675887615 rfl
  have hInt17 : (66345073744773007219748655632195758545227621863823989632866079876882635681236818807198150851881710044593526008409504974087326856689214464530195763218148507799293135091 : Int) * 1099511627776 ≤ (1660022505926 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28367435076411921803801516084265448425144218588262794674086906495985553344490376657991405559171515146214183500184142016320701221240355167647626990293773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G004082P07AtanPositive.hi) = N3.frac (1660022505926) 1099511627776 := root129_rup_cert (1660022505926 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082P07AtanValue.lo = N3.frac (415005626481) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G004082P07AtanValue.hi = N3.frac (830011252963) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1660022505924 : Int) * 274877906944 = (415005626481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082P07AtanPositive.lo) = q11EdgeS001G004082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1660022505926 : Int) * 549755813888 = (830011252963 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082P07AtanPositive.hi) = q11EdgeS001G004082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082P07 : EV := ⟨⟨((-232028063711 : Rat) / 274877906944), ((-928112254841 : Rat) / 1099511627776)⟩, ⟨((544235728451 : Rat) / 2199023255552), ((272117864227 : Rat) / 1099511627776)⟩, ⟨((415005626481 : Rat) / 274877906944), ((830011252963 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G004082P07AtU_exact : edge q11EdgeS001G004082P07U q11EdgeS001G004082Y = q11EdgeS001G004082P07 := by
  refine q11Edge082_exact q11EdgeS001G004082P07U q11EdgeS001G004082Y q11EdgeS001G004082P07LogArgument q11EdgeS001G004082P07AtanArgument q11EdgeS001G004082P07LogValue q11EdgeS001G004082P07AtanValue q11EdgeS001G004082P07
    q11EdgeS001G004082P07LogArgument_exact q11EdgeS001G004082P07AtanArgument_exact q11EdgeS001G004082P07LogValue_exact q11EdgeS001G004082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P07U = N3.frac (49996614323752637467) (39108040445614305625) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (39108040445614305625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39108040445614305624 rfl
  have hInt18 : (0 : Int) * 39108040445614305625 ≤ (49996614323752637467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49996614323752637467 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082P07LogValue.lo = N3.frac (544235728451) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G004082P07LogValue.hi = N3.frac (272117864227) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544235728451 : Int) * (2199023255552 : Int) = (544235728451 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.lo) = N3.frac (544235728451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272117864227 : Int) * (1099511627776 : Int) = (272117864227 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.hi) = N3.frac (272117864227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082P07AtanValue.lo = N3.frac (415005626481) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G004082P07AtanValue.hi = N3.frac (830011252963) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544235728451 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654787527101 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654787527101) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39108040445614305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49996614323752637467 : Int) * (-1654787527101 : Int) * (85999490418974059156031406080000 : Int) = (-82733773780225062360443490493167 : Int) * 39108040445614305625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.lo) - (1 : Rat))) = N3.frac (-82733773780225062360443490493167) (85999490418974059156031406080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537496815118587869725196288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (415005626481 : Int) * (537496815118587869725196288 : Int) = (63377941120462374091171875 : Int) * 62572864712982889 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082P07AtanValue.lo) = N3.frac (63377941120462374091171875) (537496815118587869725196288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537496815118587869725196288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (627733506707839847854243840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82733773780225062360443490493167 : Int) * 537496815118587869725196288 + (63377941120462374091171875 : Int) * 85999490418974059156031406080000) * (627733506707839847854243840000 : Int) = (-529878125554387463546394091191 : Int) * 85999490418974059156031406080000 * 537496815118587869725196288 := rfl
  have hBridge57 : ((q11EdgeS001G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P07AtanValue.lo)) = N3.frac (-529878125554387463546394091191) (627733506707839847854243840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272117864227 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827393763549 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827393763549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39108040445614305625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49996614323752637467 : Int) * (-827393763549 : Int) * (42999745209487029578015703040000 : Int) = (-41366886890037536258736116290383 : Int) * 39108040445614305625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.hi) - (1 : Rat))) = N3.frac (-41366886890037536258736116290383) (42999745209487029578015703040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (7846668833847998098178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (830011252963 : Int) * (7846668833847998098178048 : Int) = (925225417818083679140625 : Int) * 62572864712982889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082P07AtanValue.hi) = N3.frac (925225417818083679140625) (7846668833847998098178048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (7846668833847998098178048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41366886890037536258736116290383 : Int) * 7846668833847998098178048 + (925225417818083679140625 : Int) * 42999745209487029578015703040000) * (42999745209487029578015703040000 : Int) = (-36296651600394437697045491290383 : Int) * 42999745209487029578015703040000 * 7846668833847998098178048 := rfl
  have hBridge77 : ((q11EdgeS001G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P07AtanValue.hi)) = N3.frac (-36296651600394437697045491290383) (42999745209487029578015703040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (627733506707839847854243840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-928112254844 : Int) * 627733506707839847854243840000 ≤ (-529878125554387463546394091191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 544177861932516496392568438784 rfl
  have hInt80 : (-529878125554387463546394091191 : Int) * 1099511627776 < ((-928112254844 : Int)+1) * 627733506707839847854243840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83555644775323351461675401215 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P07AtanValue.lo))) = N3.frac (-928112254844) 1099511627776 := root129_rdn_cert (-928112254844 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42999745209487029578015703040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-928112254841 : Int)-1) * 42999745209487029578015703040000 < (-36296651600394437697045491290383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40450995870197025927631095201791 rfl
  have hInt84 : (-36296651600394437697045491290383 : Int) * 1099511627776 ≤ (-928112254841 : Int) * 42999745209487029578015703040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2548749339290003650384607838208 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P07AtanValue.hi))) = N3.frac (-928112254841) 1099511627776 := root129_rup_cert (-928112254841 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082P07.g.lo = N3.frac (-232028063711) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-928112254844 : Int) * 274877906944 = (-232028063711 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P07AtanValue.lo))) = q11EdgeS001G004082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082P07.g.hi = N3.frac (-928112254841) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-928112254841 : Int) * 1099511627776 = (-928112254841 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P07AtanValue.hi))) = q11EdgeS001G004082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082P07.l.lo = N3.frac (544235728451) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544235728451 : Int) * 2199023255552 = (544235728451 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.lo) = q11EdgeS001G004082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082P07.l.hi = N3.frac (272117864227) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272117864227 : Int) * 1099511627776 = (272117864227 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P07LogValue.hi) = q11EdgeS001G004082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082P07.a.lo = N3.frac (415005626481) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (415005626481 : Int) * 274877906944 = (415005626481 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G004082P07AtanValue.lo = q11EdgeS001G004082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082P07.a.hi = N3.frac (830011252963) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (830011252963 : Int) * 549755813888 = (830011252963 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G004082P07AtanValue.hi = q11EdgeS001G004082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082P07_exact : edge (q11EdgeS001G004082X - pinnedEdge 7) q11EdgeS001G004082Y = q11EdgeS001G004082P07 := by
  rw [q11EdgeS001G004082P07U_exact]
  exact q11EdgeS001G004082P07AtU_exact

end Li2Lean.P0.Q11Data
end
