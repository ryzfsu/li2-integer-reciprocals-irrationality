/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G018.Coordinates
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
def q11EdgeS004G018082P04U : Rat := ((1912087585130297402179 : Rat) / 1425974688813266605000)
def q11EdgeS004G018082P04LogArgument : Rat := ((4809615015216476569246038108444596073948041 : Rat) / 2033403813136092531312791050808226025000000)
def q11EdgeS004G018082P04AtanArgument : Rat := ((1912087585130297402179 : Rat) / 1074027970775000000000)
theorem q11EdgeS004G018082P04U_exact : q11EdgeS004G018082X - pinnedEdge 4 = q11EdgeS004G018082P04U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 32 - (24 : Int) * 1425974688813266605000) * (1425974688813266605000 : Int) = (1912087585130297402179 : Int) * 1425974688813266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G018082X - pinnedEdge 4) = N3.frac (1912087585130297402179) (1425974688813266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082P04U = N3.frac (1912087585130297402179) (1425974688813266605000) := rfl
  have hInt9 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1912087585130297402179 : Int) * 1425974688813266605000 = (1912087585130297402179 : Int) * 1425974688813266605000 := rfl
  have hBridge12 : (q11EdgeS004G018082X - pinnedEdge 4) = q11EdgeS004G018082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082P04LogArgument_exact : q11EdgeS004G018082P04U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082P04LogArgument := by
  have hBridge1 : q11EdgeS004G018082P04U = N3.frac (1912087585130297402179) (1425974688813266605000) := rfl
  have hInt2 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1912087585130297402179 : Int) * (1912087585130297402179 : Int) * (2033403813136092531312791050808226025000000 : Int) = (3656078933209412315145413108444596073948041 : Int) * 1425974688813266605000 * 1425974688813266605000 := rfl
  have hBridge6 : (q11EdgeS004G018082P04U * q11EdgeS004G018082P04U) = N3.frac (3656078933209412315145413108444596073948041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04U ^ 2) = (q11EdgeS004G018082P04U * q11EdgeS004G018082P04U) := pow_two q11EdgeS004G018082P04U
  have hBridge8 : (q11EdgeS004G018082P04U ^ 2) = N3.frac (3656078933209412315145413108444596073948041) (2033403813136092531312791050808226025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt10 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214805594155000000 : Int) * (214805594155000000 : Int) * (81336152525443701252511642032329041 : Int) = (46141443280282570164025000000000000 : Int) * 285194937762653321 * 285194937762653321 := rfl
  have hBridge14 : (q11EdgeS004G018082Y * q11EdgeS004G018082Y) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G018082Y ^ 2) = (q11EdgeS004G018082Y * q11EdgeS004G018082Y) := pow_two q11EdgeS004G018082Y
  have hBridge16 : (q11EdgeS004G018082Y ^ 2) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := hBridge15.trans hBridge14
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3656078933209412315145413108444596073948041 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 2033403813136092531312791050808226025000000) * (2033403813136092531312791050808226025000000 : Int) = (4809615015216476569246038108444596073948041 : Int) * 2033403813136092531312791050808226025000000 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082P04U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (4809615015216476569246038108444596073948041) (2033403813136092531312791050808226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082P04LogArgument = N3.frac (4809615015216476569246038108444596073948041) (2033403813136092531312791050808226025000000) := rfl
  have hInt23 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4809615015216476569246038108444596073948041 : Int) * 2033403813136092531312791050808226025000000 = (4809615015216476569246038108444596073948041 : Int) * 2033403813136092531312791050808226025000000 := rfl
  have hBridge26 : ((q11EdgeS004G018082P04U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082P04AtanArgument_exact : q11EdgeS004G018082P04U / q11EdgeS004G018082Y = q11EdgeS004G018082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G018082P04U = N3.frac (1912087585130297402179) (1425974688813266605000) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1912087585130297402179 : Int) * 285194937762653321 * (1074027970775000000000 : Int) = (1912087585130297402179 : Int) * 1425974688813266605000 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082P04U / q11EdgeS004G018082Y) = N3.frac (1912087585130297402179) (1074027970775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082P04AtanArgument = N3.frac (1912087585130297402179) (1074027970775000000000) := rfl
  have hInt10 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1912087585130297402179 : Int) * 1074027970775000000000 = (1912087585130297402179 : Int) * 1074027970775000000000 := rfl
  have hBridge13 : (q11EdgeS004G018082P04U / q11EdgeS004G018082Y) = q11EdgeS004G018082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082P04LogK : Int := 1
def q11EdgeS004G018082P04LogDown : Rat := ((1300338771913 : Rat) / 1099511627776)
def q11EdgeS004G018082P04LogUp : Rat := ((650169385957 : Rat) / 549755813888)
def q11EdgeS004G018082P04LogY : Rat := ((200827144137 : Rat) / 2399850399689)
theorem q11EdgeS004G018082P04LogK_exact : logRed q11EdgeS004G018082P04LogArgument = q11EdgeS004G018082P04LogK := by
  have hBridge1 : q11EdgeS004G018082P04LogArgument = N3.frac (4809615015216476569246038108444596073948041) (2033403813136092531312791050808226025000000) := rfl
  have hInt2 : (2033403813136092531312791050808226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (367626635611141353001738087531487934589561 : Int) * 4809615015216476569246038108444596073948041 + (-869548180841599854173172126211015170371527 : Int) * 2033403813136092531312791050808226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082P04LogArgument.num = (4809615015216476569246038108444596073948041 : Int) ∧ q11EdgeS004G018082P04LogArgument.den = (2033403813136092531312791050808226025000000 : Nat) := N3.canonical hInt2 (367626635611141353001738087531487934589561) (-869548180841599854173172126211015170371527) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4809615015216476569246038108444596073948041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4809615015216476569246038108444596073948041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4809615015216476569246038108444596073948041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2033403813136092531312791050808226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2033403813136092531312791050808226025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2033403813136092531312791050808226025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4066807626272185062625582101616452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4809615015216476569246038108444596073948041 : Int) * 1 * (4066807626272185062625582101616452050000000 : Int) = (4809615015216476569246038108444596073948041 : Int) * 2033403813136092531312791050808226025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082P04LogArgument / pow2z (1 : Int)) = N3.frac (4809615015216476569246038108444596073948041) (4066807626272185062625582101616452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4066807626272185062625582101616452050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4066807626272185062625582101616452049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4809615015216476569246038108444596073948041 : Int) * 3 ≤ (4 : Int) * 4066807626272185062625582101616452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1838385459439310542764214081132019978155877 rfl
  have hBridge42 : (q11EdgeS004G018082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4066807626272185062625582101616452050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4066807626272185062625582101616452049999999 rfl
  have hInt45 : (2 : Int) * 4066807626272185062625582101616452050000000 ≤ (4809615015216476569246038108444596073948041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6295229793105059582486950122100884121844123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G018082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4809615015216476569246038108444596073948041 : Int) - (Nat.log2 2033403813136092531312791050808226025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G018082P04LogDown_exact : rdn (q11EdgeS004G018082P04LogArgument / pow2z q11EdgeS004G018082P04LogK) = q11EdgeS004G018082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P04LogArgument = N3.frac (4809615015216476569246038108444596073948041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4066807626272185062625582101616452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4809615015216476569246038108444596073948041 : Int) * 1 * (4066807626272185062625582101616452050000000 : Int) = (4809615015216476569246038108444596073948041 : Int) * 2033403813136092531312791050808226025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P04LogArgument / pow2z q11EdgeS004G018082P04LogK) = N3.frac (4809615015216476569246038108444596073948041) (4066807626272185062625582101616452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4066807626272185062625582101616452050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1300338771913 : Int) * 4066807626272185062625582101616452050000000 ≤ (4809615015216476569246038108444596073948041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3363363061462916302155009924178155106386816 rfl
  have hInt18 : (4809615015216476569246038108444596073948041 : Int) * 1099511627776 < ((1300338771913 : Int)+1) * 4066807626272185062625582101616452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 703444564809268760470572177438296943613183 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082P04LogArgument / pow2z q11EdgeS004G018082P04LogK)) = N3.frac (1300338771913) 1099511627776 := root129_rdn_cert (1300338771913 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P04LogDown = N3.frac (1300338771913) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1300338771913 : Int) * 1099511627776 = (1300338771913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082P04LogArgument / pow2z q11EdgeS004G018082P04LogK)) = q11EdgeS004G018082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P04LogUp_exact : rup (q11EdgeS004G018082P04LogArgument / pow2z q11EdgeS004G018082P04LogK) = q11EdgeS004G018082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G018082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P04LogArgument = N3.frac (4809615015216476569246038108444596073948041) (2033403813136092531312791050808226025000000) := rfl
  have hInt10 : (2033403813136092531312791050808226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4066807626272185062625582101616452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4809615015216476569246038108444596073948041 : Int) * 1 * (4066807626272185062625582101616452050000000 : Int) = (4809615015216476569246038108444596073948041 : Int) * 2033403813136092531312791050808226025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P04LogArgument / pow2z q11EdgeS004G018082P04LogK) = N3.frac (4809615015216476569246038108444596073948041) (4066807626272185062625582101616452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4066807626272185062625582101616452050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1300338771914 : Int)-1) * 4066807626272185062625582101616452050000000 < (4809615015216476569246038108444596073948041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3363363061462916302155009924178155106386815 rfl
  have hInt18 : (4809615015216476569246038108444596073948041 : Int) * 1099511627776 ≤ (1300338771914 : Int) * 4066807626272185062625582101616452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703444564809268760470572177438296943613184 rfl
  have hBridge19 : (rup (q11EdgeS004G018082P04LogArgument / pow2z q11EdgeS004G018082P04LogK)) = N3.frac (1300338771914) 1099511627776 := root129_rup_cert (1300338771914 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P04LogUp = N3.frac (650169385957) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1300338771914 : Int) * 549755813888 = (650169385957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082P04LogArgument / pow2z q11EdgeS004G018082P04LogK)) = q11EdgeS004G018082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P04LogY_exact : logCoordinate q11EdgeS004G018082P04LogDown = q11EdgeS004G018082P04LogY := by
  have hBridge1 : q11EdgeS004G018082P04LogDown = N3.frac (1300338771913) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1300338771913 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (200827144137 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082P04LogDown - (1 : Rat)) = N3.frac (200827144137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1300338771913 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2399850399689 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082P04LogDown + (1 : Rat)) = N3.frac (2399850399689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200827144137 : Int) * 1099511627776 * (2399850399689 : Int) = (200827144137 : Int) * 1099511627776 * (2399850399689 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082P04LogDown - (1 : Rat)) / (q11EdgeS004G018082P04LogDown + (1 : Rat))) = N3.frac (200827144137) (2399850399689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082P04LogDown = ((q11EdgeS004G018082P04LogDown - (1 : Rat)) / (q11EdgeS004G018082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082P04LogDown = N3.frac (200827144137) (2399850399689) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt23 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (200827144137 : Int) * 2399850399689 = (200827144137 : Int) * 2399850399689 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082P04LogDown = q11EdgeS004G018082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082P04LogH0 : Rat := ((2445227589466781510405808122705778439856081610197568879806251006671575457399672389730758817469212000255458006288185577518390732 : Rat) / 2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385)
def q11EdgeS004G018082P04LogH1 : Rat := ((425367388107094464668042767887305666441902730273146625365516446978156658946947354570285397504590699489 : Rat) / 1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555)
def q11EdgeS004G018082P04LogH2 : Rat := ((14783407021955013475933820742957998469599710323379949118929733179374500056672 : Rat) / 73547133072995910502460782725030082254983072241952285567891517628898726143985)
def q11EdgeS004G018082P04LogH3 : Rat := ((366861290262237870147565042278376012201367106849175 : Rat) / 2554038292546690816224032335529587219622628072091757)
def q11EdgeS004G018082P04LogH4 : Rat := ((63715085226161993925536852 : Rat) / 570168912147857852078375379)
def q11EdgeS004G018082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P04LogP1 : Rat := ((40331541822223373474769 : Rat) / 5759281940887453051296721)
def q11EdgeS004G018082P04LogP2 : Rat := ((1626633265757753072963192666287466377079603361 : Rat) / 33169328474632348262649770591293340514579585351841)
def q11EdgeS004G018082P04LogP3 : Rat := ((65604627587328605307711178014726315594713494385024790363262861098609 : Rat) / 191031514475314053253144890194883330532423564264811131345172773062074613361)
def q11EdgeS004G018082P04LogP4 : Rat := ((2645935781269732935849992342759635311595569837064325569010515812959573560573722889082496321 : Rat) / 1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281)
def q11EdgeS004G018082P04LogP5 : Rat := ((106714669621197510034482658283119447023228989031587906862903231236690742675806355843219181561501503639518428824849 : Rat) / 6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601)
def q11EdgeS004G018082P04LogP6 : Rat := ((4303967160872077500240114727474619830628845807268523417448979270019175705974261740540358598833984314725387610234105287767295930421734881 : Rat) / 36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321)
theorem q11EdgeS004G018082P04LogH6_exact : hsum (q11EdgeS004G018082P04LogY ^ 2) 6 0 = q11EdgeS004G018082P04LogH6 := by
  have hBridge1 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt2 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge6 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge8 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082P04LogH5_exact : hsum (q11EdgeS004G018082P04LogY ^ 2) 5 1 = q11EdgeS004G018082P04LogH5 := by
  have hBridge1 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt2 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge6 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge8 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40331541822223373474769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5759281940887453051296721 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH6)) = q11EdgeS004G018082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 5 0 q11EdgeS004G018082P04LogH6 q11EdgeS004G018082P04LogH5 q11EdgeS004G018082P04LogH6_exact hBridge32
theorem q11EdgeS004G018082P04LogH4_exact : hsum (q11EdgeS004G018082P04LogY ^ 2) 4 2 = q11EdgeS004G018082P04LogH4 := by
  have hBridge1 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt2 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge6 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge8 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P04LogH4 = N3.frac (63715085226161993925536852) (570168912147857852078375379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63352101349761983564263931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40331541822223373474769 : Int) * (1 : Int) * (63352101349761983564263931 : Int) = (40331541822223373474769 : Int) * 5759281940887453051296721 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH5) = N3.frac (40331541822223373474769) (63352101349761983564263931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63352101349761983564263931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (570168912147857852078375379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63352101349761983564263931 + (40331541822223373474769 : Int) * 9) * (570168912147857852078375379 : Int) = (63715085226161993925536852 : Int) * 9 * 63352101349761983564263931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH5)) = N3.frac (63715085226161993925536852) (570168912147857852078375379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (570168912147857852078375379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (570168912147857852078375379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63715085226161993925536852 : Int) * 570168912147857852078375379 = (63715085226161993925536852 : Int) * 570168912147857852078375379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH5)) = q11EdgeS004G018082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 4 1 q11EdgeS004G018082P04LogH5 q11EdgeS004G018082P04LogH4 q11EdgeS004G018082P04LogH5_exact hBridge32
theorem q11EdgeS004G018082P04LogH3_exact : hsum (q11EdgeS004G018082P04LogY ^ 2) 3 3 = q11EdgeS004G018082P04LogH3 := by
  have hBridge1 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt2 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge6 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge8 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P04LogH3 = N3.frac (366861290262237870147565042278376012201367106849175) (2554038292546690816224032335529587219622628072091757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P04LogH4 = N3.frac (63715085226161993925536852) (570168912147857852078375379) := rfl
  have hInt19 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (570168912147857852078375379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (364862613220955830889147476504226745660375438870251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40331541822223373474769 : Int) * (63715085226161993925536852 : Int) * (364862613220955830889147476504226745660375438870251 : Int) = (285525291611719894059652253449895220141666854132 : Int) * 5759281940887453051296721 * 570168912147857852078375379 := rfl
  have hBridge23 : ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH4) = N3.frac (285525291611719894059652253449895220141666854132) (364862613220955830889147476504226745660375438870251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364862613220955830889147476504226745660375438870251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2554038292546690816224032335529587219622628072091757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 364862613220955830889147476504226745660375438870251 + (285525291611719894059652253449895220141666854132 : Int) * 7) * (2554038292546690816224032335529587219622628072091757 : Int) = (366861290262237870147565042278376012201367106849175 : Int) * 7 * 364862613220955830889147476504226745660375438870251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH4)) = N3.frac (366861290262237870147565042278376012201367106849175) (2554038292546690816224032335529587219622628072091757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2554038292546690816224032335529587219622628072091757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2554038292546690816224032335529587219622628072091757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366861290262237870147565042278376012201367106849175 : Int) * 2554038292546690816224032335529587219622628072091757 = (366861290262237870147565042278376012201367106849175 : Int) * 2554038292546690816224032335529587219622628072091757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH4)) = q11EdgeS004G018082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 3 2 q11EdgeS004G018082P04LogH4 q11EdgeS004G018082P04LogH3 q11EdgeS004G018082P04LogH4_exact hBridge32
theorem q11EdgeS004G018082P04LogH2_exact : hsum (q11EdgeS004G018082P04LogY ^ 2) 2 4 = q11EdgeS004G018082P04LogH2 := by
  have hBridge1 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt2 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge6 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge8 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P04LogH2 = N3.frac (14783407021955013475933820742957998469599710323379949118929733179374500056672) (73547133072995910502460782725030082254983072241952285567891517628898726143985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P04LogH3 = N3.frac (366861290262237870147565042278376012201367106849175) (2554038292546690816224032335529587219622628072091757) := rfl
  have hInt19 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2554038292546690816224032335529587219622628072091757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14709426614599182100492156545006016450996614448390457113578303525779745228797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40331541822223373474769 : Int) * (366861290262237870147565042278376012201367106849175 : Int) * (14709426614599182100492156545006016450996614448390457113578303525779745228797 : Int) = (14796081471166275088332839590396403720619174997898401070285930718950965575 : Int) * 5759281940887453051296721 * 2554038292546690816224032335529587219622628072091757 := rfl
  have hBridge23 : ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH3) = N3.frac (14796081471166275088332839590396403720619174997898401070285930718950965575) (14709426614599182100492156545006016450996614448390457113578303525779745228797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14709426614599182100492156545006016450996614448390457113578303525779745228797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73547133072995910502460782725030082254983072241952285567891517628898726143985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14709426614599182100492156545006016450996614448390457113578303525779745228797 + (14796081471166275088332839590396403720619174997898401070285930718950965575 : Int) * 5) * (73547133072995910502460782725030082254983072241952285567891517628898726143985 : Int) = (14783407021955013475933820742957998469599710323379949118929733179374500056672 : Int) * 5 * 14709426614599182100492156545006016450996614448390457113578303525779745228797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH3)) = N3.frac (14783407021955013475933820742957998469599710323379949118929733179374500056672) (73547133072995910502460782725030082254983072241952285567891517628898726143985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73547133072995910502460782725030082254983072241952285567891517628898726143985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73547133072995910502460782725030082254983072241952285567891517628898726143985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14783407021955013475933820742957998469599710323379949118929733179374500056672 : Int) * 73547133072995910502460782725030082254983072241952285567891517628898726143985 = (14783407021955013475933820742957998469599710323379949118929733179374500056672 : Int) * 73547133072995910502460782725030082254983072241952285567891517628898726143985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH3)) = q11EdgeS004G018082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 2 3 q11EdgeS004G018082P04LogH3 q11EdgeS004G018082P04LogH2 q11EdgeS004G018082P04LogH3_exact hBridge32
theorem q11EdgeS004G018082P04LogH1_exact : hsum (q11EdgeS004G018082P04LogY ^ 2) 1 5 = q11EdgeS004G018082P04LogH1 := by
  have hBridge1 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt2 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge6 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge8 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P04LogH1 = N3.frac (425367388107094464668042767887305666441902730273146625365516446978156658946947354570285397504590699489) (1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P04LogH2 = N3.frac (14783407021955013475933820742957998469599710323379949118929733179374500056672) (73547133072995910502460782725030082254983072241952285567891517628898726143985) := rfl
  have hInt19 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73547133072995910502460782725030082254983072241952285567891517628898726143985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (423578675311351676710434916865013922885215189443710447064135059561660974652835449419757412468404373185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40331541822223373474769 : Int) * (14783407021955013475933820742957998469599710323379949118929733179374500056672 : Int) * (423578675311351676710434916865013922885215189443710447064135059561660974652835449419757412468404373185 : Int) = (596237598580929319202617007430581185562513609812059433793795805498561431370635050175995012062108768 : Int) * 5759281940887453051296721 * 73547133072995910502460782725030082254983072241952285567891517628898726143985 := rfl
  have hBridge23 : ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH2) = N3.frac (596237598580929319202617007430581185562513609812059433793795805498561431370635050175995012062108768) (423578675311351676710434916865013922885215189443710447064135059561660974652835449419757412468404373185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (423578675311351676710434916865013922885215189443710447064135059561660974652835449419757412468404373185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 423578675311351676710434916865013922885215189443710447064135059561660974652835449419757412468404373185 + (596237598580929319202617007430581185562513609812059433793795805498561431370635050175995012062108768 : Int) * 3) * (1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555 : Int) = (425367388107094464668042767887305666441902730273146625365516446978156658946947354570285397504590699489 : Int) * 3 * 423578675311351676710434916865013922885215189443710447064135059561660974652835449419757412468404373185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH2)) = N3.frac (425367388107094464668042767887305666441902730273146625365516446978156658946947354570285397504590699489) (1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (425367388107094464668042767887305666441902730273146625365516446978156658946947354570285397504590699489 : Int) * 1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555 = (425367388107094464668042767887305666441902730273146625365516446978156658946947354570285397504590699489 : Int) * 1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH2)) = q11EdgeS004G018082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 1 4 q11EdgeS004G018082P04LogH2 q11EdgeS004G018082P04LogH1 q11EdgeS004G018082P04LogH2_exact hBridge32
theorem q11EdgeS004G018082P04LogH0_exact : hsum (q11EdgeS004G018082P04LogY ^ 2) 0 6 = q11EdgeS004G018082P04LogH0 := by
  have hBridge1 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt2 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge6 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge8 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P04LogH0 = N3.frac (2445227589466781510405808122705778439856081610197568879806251006671575457399672389730758817469212000255458006288185577518390732) (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P04LogH1 = N3.frac (425367388107094464668042767887305666441902730273146625365516446978156658946947354570285397504590699489) (1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555) := rfl
  have hInt19 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40331541822223373474769 : Int) * (425367388107094464668042767887305666441902730273146625365516446978156658946947354570285397504590699489 : Int) * (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 : Int) = (5718574201083733869399587912001644560724156631661916564664171182709230831419442504278381210315990391836486118377326067564347 : Int) * 5759281940887453051296721 * 1270736025934055030131304750595041768655645568331131341192405178684982923958506348259272237405213119555 := rfl
  have hBridge23 : ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH1) = N3.frac (5718574201083733869399587912001644560724156631661916564664171182709230831419442504278381210315990391836486118377326067564347) (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 + (5718574201083733869399587912001644560724156631661916564664171182709230831419442504278381210315990391836486118377326067564347 : Int) * 1) * (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 : Int) = (2445227589466781510405808122705778439856081610197568879806251006671575457399672389730758817469212000255458006288185577518390732 : Int) * 1 * 2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH1)) = N3.frac (2445227589466781510405808122705778439856081610197568879806251006671575457399672389730758817469212000255458006288185577518390732) (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2445227589466781510405808122705778439856081610197568879806251006671575457399672389730758817469212000255458006288185577518390732 : Int) * 2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 = (2445227589466781510405808122705778439856081610197568879806251006671575457399672389730758817469212000255458006288185577518390732 : Int) * 2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P04LogY ^ 2) * q11EdgeS004G018082P04LogH1)) = q11EdgeS004G018082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 0 5 q11EdgeS004G018082P04LogH1 q11EdgeS004G018082P04LogH0 q11EdgeS004G018082P04LogH1_exact hBridge32
theorem q11EdgeS004G018082P04LogP0_exact : (q11EdgeS004G018082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P04LogP0 := by
  have hBridge1 : q11EdgeS004G018082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082P04LogP1_exact : (q11EdgeS004G018082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P04LogP1 := by
  have hBridge1 : q11EdgeS004G018082P04LogP1 = N3.frac (40331541822223373474769) (5759281940887453051296721) := rfl
  have hBridge2 : q11EdgeS004G018082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt4 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge8 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge10 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40331541822223373474769 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 1 * 5759281940887453051296721 := rfl
  have hBridge15 : (q11EdgeS004G018082P04LogP0 * (q11EdgeS004G018082P04LogY ^ 2)) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40331541822223373474769 : Int) * 5759281940887453051296721 = (40331541822223373474769 : Int) * 5759281940887453051296721 := rfl
  have hBridge19 : (q11EdgeS004G018082P04LogP0 * (q11EdgeS004G018082P04LogY ^ 2)) = q11EdgeS004G018082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 0 q11EdgeS004G018082P04LogP0 q11EdgeS004G018082P04LogP1 q11EdgeS004G018082P04LogP0_exact hBridge19
theorem q11EdgeS004G018082P04LogP2_exact : (q11EdgeS004G018082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P04LogP2 := by
  have hBridge1 : q11EdgeS004G018082P04LogP2 = N3.frac (1626633265757753072963192666287466377079603361) (33169328474632348262649770591293340514579585351841) := rfl
  have hBridge2 : q11EdgeS004G018082P04LogP1 = N3.frac (40331541822223373474769) (5759281940887453051296721) := rfl
  have hBridge3 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt4 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge8 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge10 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge9.trans hBridge8
  have hInt11 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33169328474632348262649770591293340514579585351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40331541822223373474769 : Int) * (40331541822223373474769 : Int) * (33169328474632348262649770591293340514579585351841 : Int) = (1626633265757753072963192666287466377079603361 : Int) * 5759281940887453051296721 * 5759281940887453051296721 := rfl
  have hBridge15 : (q11EdgeS004G018082P04LogP1 * (q11EdgeS004G018082P04LogY ^ 2)) = N3.frac (1626633265757753072963192666287466377079603361) (33169328474632348262649770591293340514579585351841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33169328474632348262649770591293340514579585351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33169328474632348262649770591293340514579585351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1626633265757753072963192666287466377079603361 : Int) * 33169328474632348262649770591293340514579585351841 = (1626633265757753072963192666287466377079603361 : Int) * 33169328474632348262649770591293340514579585351841 := rfl
  have hBridge19 : (q11EdgeS004G018082P04LogP1 * (q11EdgeS004G018082P04LogY ^ 2)) = q11EdgeS004G018082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 1 q11EdgeS004G018082P04LogP1 q11EdgeS004G018082P04LogP2 q11EdgeS004G018082P04LogP1_exact hBridge19
theorem q11EdgeS004G018082P04LogP3_exact : (q11EdgeS004G018082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P04LogP3 := by
  have hBridge1 : q11EdgeS004G018082P04LogP3 = N3.frac (65604627587328605307711178014726315594713494385024790363262861098609) (191031514475314053253144890194883330532423564264811131345172773062074613361) := rfl
  have hBridge2 : q11EdgeS004G018082P04LogP2 = N3.frac (1626633265757753072963192666287466377079603361) (33169328474632348262649770591293340514579585351841) := rfl
  have hBridge3 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt4 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge8 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge10 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge9.trans hBridge8
  have hInt11 : (33169328474632348262649770591293340514579585351841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (191031514475314053253144890194883330532423564264811131345172773062074613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1626633265757753072963192666287466377079603361 : Int) * (40331541822223373474769 : Int) * (191031514475314053253144890194883330532423564264811131345172773062074613361 : Int) = (65604627587328605307711178014726315594713494385024790363262861098609 : Int) * 33169328474632348262649770591293340514579585351841 * 5759281940887453051296721 := rfl
  have hBridge15 : (q11EdgeS004G018082P04LogP2 * (q11EdgeS004G018082P04LogY ^ 2)) = N3.frac (65604627587328605307711178014726315594713494385024790363262861098609) (191031514475314053253144890194883330532423564264811131345172773062074613361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (191031514475314053253144890194883330532423564264811131345172773062074613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (191031514475314053253144890194883330532423564264811131345172773062074613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65604627587328605307711178014726315594713494385024790363262861098609 : Int) * 191031514475314053253144890194883330532423564264811131345172773062074613361 = (65604627587328605307711178014726315594713494385024790363262861098609 : Int) * 191031514475314053253144890194883330532423564264811131345172773062074613361 := rfl
  have hBridge19 : (q11EdgeS004G018082P04LogP2 * (q11EdgeS004G018082P04LogY ^ 2)) = q11EdgeS004G018082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 2 q11EdgeS004G018082P04LogP2 q11EdgeS004G018082P04LogP3 q11EdgeS004G018082P04LogP2_exact hBridge19
theorem q11EdgeS004G018082P04LogP4_exact : (q11EdgeS004G018082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P04LogP4 := by
  have hBridge1 : q11EdgeS004G018082P04LogP4 = N3.frac (2645935781269732935849992342759635311595569837064325569010515812959573560573722889082496321) (1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281) := rfl
  have hBridge2 : q11EdgeS004G018082P04LogP3 = N3.frac (65604627587328605307711178014726315594713494385024790363262861098609) (191031514475314053253144890194883330532423564264811131345172773062074613361) := rfl
  have hBridge3 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt4 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge8 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge10 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge9.trans hBridge8
  have hInt11 : (191031514475314053253144890194883330532423564264811131345172773062074613361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65604627587328605307711178014726315594713494385024790363262861098609 : Int) * (40331541822223373474769 : Int) * (1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281 : Int) = (2645935781269732935849992342759635311595569837064325569010515812959573560573722889082496321 : Int) * 191031514475314053253144890194883330532423564264811131345172773062074613361 * 5759281940887453051296721 := rfl
  have hBridge15 : (q11EdgeS004G018082P04LogP3 * (q11EdgeS004G018082P04LogY ^ 2)) = N3.frac (2645935781269732935849992342759635311595569837064325569010515812959573560573722889082496321) (1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2645935781269732935849992342759635311595569837064325569010515812959573560573722889082496321 : Int) * 1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281 = (2645935781269732935849992342759635311595569837064325569010515812959573560573722889082496321 : Int) * 1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281 := rfl
  have hBridge19 : (q11EdgeS004G018082P04LogP3 * (q11EdgeS004G018082P04LogY ^ 2)) = q11EdgeS004G018082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 3 q11EdgeS004G018082P04LogP3 q11EdgeS004G018082P04LogP4 q11EdgeS004G018082P04LogP3_exact hBridge19
theorem q11EdgeS004G018082P04LogP5_exact : (q11EdgeS004G018082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P04LogP5 := by
  have hBridge1 : q11EdgeS004G018082P04LogP5 = N3.frac (106714669621197510034482658283119447023228989031587906862903231236690742675806355843219181561501503639518428824849) (6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601) := rfl
  have hBridge2 : q11EdgeS004G018082P04LogP4 = N3.frac (2645935781269732935849992342759635311595569837064325569010515812959573560573722889082496321) (1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281) := rfl
  have hBridge3 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt4 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge8 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge10 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge9.trans hBridge8
  have hInt11 : (1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2645935781269732935849992342759635311595569837064325569010515812959573560573722889082496321 : Int) * (40331541822223373474769 : Int) * (6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601 : Int) = (106714669621197510034482658283119447023228989031587906862903231236690742675806355843219181561501503639518428824849 : Int) * 1100204351458056303143986797051984215286273219334312849517233920939379154942429738752616655762089281 * 5759281940887453051296721 := rfl
  have hBridge15 : (q11EdgeS004G018082P04LogP4 * (q11EdgeS004G018082P04LogY ^ 2)) = N3.frac (106714669621197510034482658283119447023228989031587906862903231236690742675806355843219181561501503639518428824849) (6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106714669621197510034482658283119447023228989031587906862903231236690742675806355843219181561501503639518428824849 : Int) * 6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601 = (106714669621197510034482658283119447023228989031587906862903231236690742675806355843219181561501503639518428824849 : Int) * 6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601 := rfl
  have hBridge19 : (q11EdgeS004G018082P04LogP4 * (q11EdgeS004G018082P04LogY ^ 2)) = q11EdgeS004G018082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 4 q11EdgeS004G018082P04LogP4 q11EdgeS004G018082P04LogP5 q11EdgeS004G018082P04LogP4_exact hBridge19
theorem q11EdgeS004G018082P04LogP6_exact : (q11EdgeS004G018082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P04LogP6 := by
  have hBridge1 : q11EdgeS004G018082P04LogP6 = N3.frac (4303967160872077500240114727474619830628845807268523417448979270019175705974261740540358598833984314725387610234105287767295930421734881) (36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321) := rfl
  have hBridge2 : q11EdgeS004G018082P04LogP5 = N3.frac (106714669621197510034482658283119447023228989031587906862903231236690742675806355843219181561501503639518428824849) (6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601) := rfl
  have hBridge3 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hInt4 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge8 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge10 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge9.trans hBridge8
  have hInt11 : (6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106714669621197510034482658283119447023228989031587906862903231236690742675806355843219181561501503639518428824849 : Int) * (40331541822223373474769 : Int) * (36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321 : Int) = (4303967160872077500240114727474619830628845807268523417448979270019175705974261740540358598833984314725387610234105287767295930421734881 : Int) * 6336387052638176042951710479983835831935993385885472631796329442828223965112345317471377756516613012632783169272229224547601 * 5759281940887453051296721 := rfl
  have hBridge15 : (q11EdgeS004G018082P04LogP5 * (q11EdgeS004G018082P04LogY ^ 2)) = N3.frac (4303967160872077500240114727474619830628845807268523417448979270019175705974261740540358598833984314725387610234105287767295930421734881) (36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4303967160872077500240114727474619830628845807268523417448979270019175705974261740540358598833984314725387610234105287767295930421734881 : Int) * 36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321 = (4303967160872077500240114727474619830628845807268523417448979270019175705974261740540358598833984314725387610234105287767295930421734881 : Int) * 36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321 := rfl
  have hBridge19 : (q11EdgeS004G018082P04LogP5 * (q11EdgeS004G018082P04LogY ^ 2)) = q11EdgeS004G018082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04LogY ^ 2) 5 q11EdgeS004G018082P04LogP5 q11EdgeS004G018082P04LogP6 q11EdgeS004G018082P04LogP5_exact hBridge19
def q11EdgeS004G018082P04LogPositive : QI := ⟨((946576045699 : Rat) / 1099511627776), ((946576045701 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P04LogPositive_exact : logPos q11EdgeS004G018082P04LogArgument q11EdgeS004G018082P04LogK = q11EdgeS004G018082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082P04LogArgument q11EdgeS004G018082P04LogK q11EdgeS004G018082P04LogDown q11EdgeS004G018082P04LogUp q11EdgeS004G018082P04LogY q11EdgeS004G018082P04LogH0 q11EdgeS004G018082P04LogP6 q11EdgeS004G018082P04LogPositive
    q11EdgeS004G018082P04LogDown_exact q11EdgeS004G018082P04LogUp_exact q11EdgeS004G018082P04LogY_exact q11EdgeS004G018082P04LogH0_exact q11EdgeS004G018082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P04LogDown = N3.frac (1300338771913) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082P04LogUp = N3.frac (650169385957) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G018082P04LogY = N3.frac (200827144137) (2399850399689) := rfl
  have hBridge7 : q11EdgeS004G018082P04LogH0 = N3.frac (2445227589466781510405808122705778439856081610197568879806251006671575457399672389730758817469212000255458006288185577518390732) (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385) := rfl
  have hBridge8 : q11EdgeS004G018082P04LogP6 = N3.frac (4303967160872077500240114727474619830628845807268523417448979270019175705974261740540358598833984314725387610234105287767295930421734881) (36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1300338771913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1300338771912 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2399850399689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2399850399688 rfl
  have hInt15 : (0 : Int) * 2399850399689 ≤ (200827144137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200827144137 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G018082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (200827144137 : Int) * (2445227589466781510405808122705778439856081610197568879806251006671575457399672389730758817469212000255458006288185577518390732 : Int) * (5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265 : Int) = (491068073557614393363753793220598749183764287067182214471835599550433833004075710229038339658273111935112945849788097336490442303648938284 : Int) * 2399850399689 * 2439509015265697776536408534793776795295357453565906963241586835488866226568252947226480436258896009863621520169808251450826385 := rfl
  have hBridge21 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0) = N3.frac (491068073557614393363753793220598749183764287067182214471835599550433833004075710229038339658273111935112945849788097336490442303648938284) (5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (491068073557614393363753793220598749183764287067182214471835599550433833004075710229038339658273111935112945849788097336490442303648938284 : Int) * (5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265 : Int) = (982136147115228786727507586441197498367528574134364428943671199100867666008151420458076679316546223870225891699576194672980884607297876568 : Int) * 1 * 5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0)) = N3.frac (982136147115228786727507586441197498367528574134364428943671199100867666008151420458076679316546223870225891699576194672980884607297876568) (5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (87577835484495158373535726552941962609449746428648045510825074978916665988964692961931728729690230408490660262268107269503128341462447433202221646264452426624169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200827144137 : Int) * (4303967160872077500240114727474619830628845807268523417448979270019175705974261740540358598833984314725387610234105287767295930421734881 : Int) * (87577835484495158373535726552941962609449746428648045510825074978916665988964692961931728729690230408490660262268107269503128341462447433202221646264452426624169 : Int) = (864353433377371374759356172483961950734977744286263874619185980703666042257621794579663092593699928107352589173678638939676602733539274144187542697 : Int) * 2399850399689 * 36493039522732122662773236490518091943564845968355657755576632835488828303964996553312174232931484643764607988264143612390704439291697729917639716321 := rfl
  have hBridge31 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) = N3.frac (864353433377371374759356172483961950734977744286263874619185980703666042257621794579663092593699928107352589173678638939676602733539274144187542697) (87577835484495158373535726552941962609449746428648045510825074978916665988964692961931728729690230408490660262268107269503128341462447433202221646264452426624169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2399850399689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (200827144137 : Int) * (200827144137 : Int) * (5759281940887453051296721 : Int) = (40331541822223373474769 : Int) * 2399850399689 * 2399850399689 := rfl
  have hBridge36 : (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) = N3.frac (40331541822223373474769) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G018082P04LogY ^ 2) = (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogY) := pow_two q11EdgeS004G018082P04LogY
  have hBridge38 : (q11EdgeS004G018082P04LogY ^ 2) = N3.frac (40331541822223373474769) (5759281940887453051296721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5759281940887453051296721 - (40331541822223373474769 : Int) * 1) * (5759281940887453051296721 : Int) = (5718950399065229677821952 : Int) * 1 * 5759281940887453051296721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2)) = N3.frac (5718950399065229677821952) (5759281940887453051296721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (87577835484495158373535726552941962609449746428648045510825074978916665988964692961931728729690230408490660262268107269503128341462447433202221646264452426624169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5759281940887453051296721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (86964538693194393790870871402457600886691133409337280617880984227873954308147776640662288817172232118148045247676929616329560605671239997765220440026621545545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5718950399065229677821952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (864353433377371374759356172483961950734977744286263874619185980703666042257621794579663092593699928107352589173678638939676602733539274144187542697 : Int) * 5759281940887453051296721 * (86964538693194393790870871402457600886691133409337280617880984227873954308147776640662288817172232118148045247676929616329560605671239997765220440026621545545728 : Int) = (864353433377371374759356172483961950734977744286263874619185980703666042257621794579663092593699928107352589173678638939676602733539274144187542697 : Int) * 87577835484495158373535726552941962609449746428648045510825074978916665988964692961931728729690230408490660262268107269503128341462447433202221646264452426624169 * (5718950399065229677821952 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2))) = N3.frac (864353433377371374759356172483961950734977744286263874619185980703666042257621794579663092593699928107352589173678638939676602733539274144187542697) (86964538693194393790870871402457600886691133409337280617880984227873954308147776640662288817172232118148045247676929616329560605671239997765220440026621545545728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (86964538693194393790870871402457600886691133409337280617880984227873954308147776640662288817172232118148045247676929616329560605671239997765220440026621545545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (43482269346597196895435435701228800443345566704668640308940492113936977154073888320331144408586116059074022623838464808164780302835619998882610220013310772772864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (864353433377371374759356172483961950734977744286263874619185980703666042257621794579663092593699928107352589173678638939676602733539274144187542697 : Int) * (43482269346597196895435435701228800443345566704668640308940492113936977154073888320331144408586116059074022623838464808164780302835619998882610220013310772772864 : Int) = (864353433377371374759356172483961950734977744286263874619185980703666042257621794579663092593699928107352589173678638939676602733539274144187542697 : Int) * 1 * 86964538693194393790870871402457600886691133409337280617880984227873954308147776640662288817172232118148045247676929616329560605671239997765220440026621545545728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2)))) = N3.frac (864353433377371374759356172483961950734977744286263874619185980703666042257621794579663092593699928107352589173678638939676602733539274144187542697) (43482269346597196895435435701228800443345566704668640308940492113936977154073888320331144408586116059074022623838464808164780302835619998882610220013310772772864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G018082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G018082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G018082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G018082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((650169385957 : Int) * 1099511627776 - (1300338771913 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G018082P04LogUp - q11EdgeS004G018082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1300338771913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1300338771913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1300338771913 : Int) = (1 : Int) * 1099511627776 * (1300338771913 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G018082P04LogUp - q11EdgeS004G018082P04LogDown) / q11EdgeS004G018082P04LogDown) = N3.frac (1) (1300338771913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (43482269346597196895435435701228800443345566704668640308940492113936977154073888320331144408586116059074022623838464808164780302835619998882610220013310772772864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((982136147115228786727507586441197498367528574134364428943671199100867666008151420458076679316546223870225891699576194672980884607297876568 : Int) * 43482269346597196895435435701228800443345566704668640308940492113936977154073888320331144408586116059074022623838464808164780302835619998882610220013310772772864 - (864353433377371374759356172483961950734977744286263874619185980703666042257621794579663092593699928107352589173678638939676602733539274144187542697 : Int) * 5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265) * (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 : Int) = (2808393955240179620570742232863921228830411972494897840006478561153216520584517599072703997751217171952341236133498865898731110170976657310132910893481594184472023 : Int) * 5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265 * 43482269346597196895435435701228800443345566704668640308940492113936977154073888320331144408586116059074022623838464808164780302835619998882610220013310772772864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2))))) = N3.frac (2808393955240179620570742232863921228830411972494897840006478561153216520584517599072703997751217171952341236133498865898731110170976657310132910893481594184472023) (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G018082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2808393955240179620570742232863921228830411972494897840006478561153216520584517599072703997751217171952341236133498865898731110170976657310132910893481594184472023 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640) * (1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000 : Int) = (1374449227331909450504628265617949600517505058327043211155152223205024048383765054824847856581618830150629519298500804393598389688937587695375530490714557563166822273952891725863 : Int) * 16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2))))) + ((q11EdgeS004G018082P04LogK : Rat) * L2.lo)) = N3.frac (1374449227331909450504628265617949600517505058327043211155152223205024048383765054824847856581618830150629519298500804393598389688937587695375530490714557563166822273952891725863) (1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (43482269346597196895435435701228800443345566704668640308940492113936977154073888320331144408586116059074022623838464808164780302835619998882610220013310772772864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((982136147115228786727507586441197498367528574134364428943671199100867666008151420458076679316546223870225891699576194672980884607297876568 : Int) * 43482269346597196895435435701228800443345566704668640308940492113936977154073888320331144408586116059074022623838464808164780302835619998882610220013310772772864 + (864353433377371374759356172483961950734977744286263874619185980703666042257621794579663092593699928107352589173678638939676602733539274144187542697 : Int) * 5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265) * (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 : Int) = (2808393955240845172714442808822485933083224623196963772869578984336673293789659421925242366533043512533638385078141527392394842722960208294237736134572618592348713 : Int) * 5854456685330303611552378628285436105379417119746267084039110398214556303539275066239921298960650677153099391560536107394755914171596994265 * 43482269346597196895435435701228800443345566704668640308940492113936977154073888320331144408586116059074022623838464808164780302835619998882610220013310772772864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2))))) = N3.frac (2808393955240845172714442808822485933083224623196963772869578984336673293789659421925242366533043512533638385078141527392394842722960208294237736134572618592348713) (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1300338771913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2808393955240845172714442808822485933083224623196963772869578984336673293789659421925242366533043512533638385078141527392394842722960208294237736134572618592348713 : Int) * 1300338771913 + (1 : Int) * 16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640) * (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 : Int) = (2808393955253719259114106023910802427930966210973323302444415583604016276315235130656046506289100444715987099804158969323551323227529869945831767250072176765757993 : Int) * 16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 * 1300338771913 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2))))) + ((q11EdgeS004G018082P04LogUp - q11EdgeS004G018082P04LogDown) / q11EdgeS004G018082P04LogDown)) = N3.frac (2808393955253719259114106023910802427930966210973323302444415583604016276315235130656046506289100444715987099804158969323551323227529869945831767250072176765757993) (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G018082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2808393955253719259114106023910802427930966210973323302444415583604016276315235130656046506289100444715987099804158969323551323227529869945831767250072176765757993 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640) * (1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000 : Int) = (1374449227333200691059447798464907867720387527620961682549559978640213980467816150887241831338069647236560663466206889418199726336613199342680284440183389224472800565913143023577 : Int) * 16740673698439920804742642744973088170688043181297426518942089463865736204318447003327490597305654682743498710177808951143440416591713699569804934705124647517552640 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2))))) + ((q11EdgeS004G018082P04LogUp - q11EdgeS004G018082P04LogDown) / q11EdgeS004G018082P04LogDown)) + ((q11EdgeS004G018082P04LogK : Rat) * L2.hi)) = N3.frac (1374449227333200691059447798464907867720387527620961682549559978640213980467816150887241831338069647236560663466206889418199726336613199342680284440183389224472800565913143023577) (1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (946576045699 : Int) * 1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000 ≤ (1374449227331909450504628265617949600517505058327043211155152223205024048383765054824847856581618830150629519298500804393598389688937587695375530490714557563166822273952891725863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545431205667602359529122105581711867533252637801450432817141949179972441891025472994225038765981693220135129911104663839868391241457893782193812656570061535237787445909088370688 rfl
  have hInt114 : (1374449227331909450504628265617949600517505058327043211155152223205024048383765054824847856581618830150629519298500804393598389688937587695375530490714557563166822273952891725863 : Int) * 1099511627776 < ((946576045699 : Int)+1) * 1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1051083848886375683525710614695415223940140152162980044224301824458346211627503179514271302682387779545167405162920390247144893116730134512350877924286704928762212554090911629311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2))))) + ((q11EdgeS004G018082P04LogK : Rat) * L2.lo))) = N3.frac (946576045699) 1099511627776 := root129_rdn_cert (946576045699 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((946576045701 : Int)-1) * 1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000 < (1374449227333200691059447798464907867720387527620961682549559978640213980467816150887241831338069647236560663466206889418199726336613199342680284440183389224472800565913143023577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368650155393634238953273247886243028630495708135983637799891673003562468292240064365619747954997412943478872176752272704029876027744683611289072575175800864573865685445616074751 rfl
  have hInt118 : (1374449227333200691059447798464907867720387527620961682549559978640213980467816150887241831338069647236560663466206889418199726336613199342680284440183389224472800565913143023577 : Int) * 1099511627776 ≤ (946576045701 : Int) * 1596515054553978043054832720277127091473392789964430477041443773638318653518528652508496341448369472765302535074025054087013284358188028294544690580856766464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1227864899160343804101559472390884062842897081828446839241552100634756185226288588142876593493372059821823662897272781382983408330443344683255618005680965599426134314554383925248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2))))) + ((q11EdgeS004G018082P04LogUp - q11EdgeS004G018082P04LogDown) / q11EdgeS004G018082P04LogDown)) + ((q11EdgeS004G018082P04LogK : Rat) * L2.hi))) = N3.frac (946576045701) 1099511627776 := root129_rup_cert (946576045701 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G018082P04LogPositive.lo = N3.frac (946576045699) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G018082P04LogPositive.hi = N3.frac (946576045701) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (946576045699 : Int) * 1099511627776 = (946576045699 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2))))) + ((q11EdgeS004G018082P04LogK : Rat) * L2.lo))) = q11EdgeS004G018082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (946576045701 : Int) * 1099511627776 = (946576045701 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G018082P04LogY * q11EdgeS004G018082P04LogP6) / ((1 : Rat) - (q11EdgeS004G018082P04LogY ^ 2))))) + ((q11EdgeS004G018082P04LogUp - q11EdgeS004G018082P04LogDown) / q11EdgeS004G018082P04LogDown)) + ((q11EdgeS004G018082P04LogK : Rat) * L2.hi))) = q11EdgeS004G018082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G018082P04LogValue : QI := ⟨((946576045699 : Rat) / 1099511627776), ((946576045701 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P04LogValue_exact : logI q11EdgeS004G018082P04LogArgument = q11EdgeS004G018082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082P04LogArgument q11EdgeS004G018082P04LogK q11EdgeS004G018082P04LogPositive q11EdgeS004G018082P04LogValue q11EdgeS004G018082P04LogK_exact q11EdgeS004G018082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P04LogArgument = N3.frac (4809615015216476569246038108444596073948041) (2033403813136092531312791050808226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2033403813136092531312791050808226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033403813136092531312791050808226024999999 rfl
  have hInt7 : (0 : Int) * 2033403813136092531312791050808226025000000 < (4809615015216476569246038108444596073948041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4809615015216476569246038108444596073948040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P04LogPositive.lo = N3.frac (946576045699) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082P04LogPositive.hi = N3.frac (946576045701) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G018082P04LogValue.lo = N3.frac (946576045699) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082P04LogValue.hi = N3.frac (946576045701) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (946576045699 : Int) * 1099511627776 = (946576045699 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082P04LogPositive.lo = q11EdgeS004G018082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (946576045701 : Int) * 1099511627776 = (946576045701 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G018082P04LogPositive.hi = q11EdgeS004G018082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082P04AtanMagnitude : Rat := ((1912087585130297402179 : Rat) / 1074027970775000000000)
def q11EdgeS004G018082P04AtanReduced : Rat := ((1074027970775000000000 : Rat) / 1912087585130297402179)
def q11EdgeS004G018082P04AtanRatio : Rat := ((235968356419702597821 : Rat) / 4898203141035594804358)
def q11EdgeS004G018082P04AtanDown : Rat := ((52968393551 : Rat) / 1099511627776)
def q11EdgeS004G018082P04AtanUp : Rat := ((3310524597 : Rat) / 68719476736)
def q11EdgeS004G018082P04AtanIndex : Nat := 2
theorem q11EdgeS004G018082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082P04AtanArgument = q11EdgeS004G018082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082P04AtanArgument = N3.frac (1912087585130297402179) (1074027970775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (0 : Int) * 1074027970775000000000 ≤ (1912087585130297402179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1912087585130297402179 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082P04AtanMagnitude = N3.frac (1912087585130297402179) (1074027970775000000000) := rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1912087585130297402179 : Int) * 1074027970775000000000 = (1912087585130297402179 : Int) * 1074027970775000000000 := rfl
  have hBridge11 : q11EdgeS004G018082P04AtanArgument = q11EdgeS004G018082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082P04AtanMagnitude = q11EdgeS004G018082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G018082P04AtanMagnitude = N3.frac (1912087585130297402179) (1074027970775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt5 : (1 : Int) * 1074027970775000000000 < (1912087585130297402179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 838059614355297402178 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1074027970775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1912087585130297402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1912087585130297402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1074027970775000000000 * (1912087585130297402179 : Int) = (1074027970775000000000 : Int) * 1 * (1912087585130297402179 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082P04AtanMagnitude) = N3.frac (1074027970775000000000) (1912087585130297402179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082P04AtanReduced = N3.frac (1074027970775000000000) (1912087585130297402179) := rfl
  have hInt14 : (1912087585130297402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1912087585130297402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1074027970775000000000 : Int) * 1912087585130297402179 = (1074027970775000000000 : Int) * 1912087585130297402179 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082P04AtanMagnitude) = q11EdgeS004G018082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082P04AtanIndex_exact : atIdx q11EdgeS004G018082P04AtanReduced = q11EdgeS004G018082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G018082P04AtanReduced = N3.frac (1074027970775000000000) (1912087585130297402179) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1912087585130297402179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1912087585130297402178 rfl
  have hInt12 : (1 : Int) * 1912087585130297402179 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6680136181069702597821 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1912087585130297402179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1912087585130297402178 rfl
  have hInt24 : (3 : Int) * 1912087585130297402179 ≤ (1074027970775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2855961010809107793463 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1912087585130297402179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1912087585130297402178 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1074027970775000000000 : Int) * 8 < (5 : Int) * 1912087585130297402179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 968214159451487010894 rfl
  have hBridge37 : q11EdgeS004G018082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G018082P04AtanIndex]
theorem q11EdgeS004G018082P04AtanRatio_exact : (q11EdgeS004G018082P04AtanReduced - (q11EdgeS004G018082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082P04AtanReduced * ((q11EdgeS004G018082P04AtanIndex : Rat) / 4)) = q11EdgeS004G018082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G018082P04AtanReduced = N3.frac (1074027970775000000000) (1912087585130297402179) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G018082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G018082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1912087585130297402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3824175170260594804358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1074027970775000000000 : Int) * 2 - (1 : Int) * 1912087585130297402179) * (3824175170260594804358 : Int) = (235968356419702597821 : Int) * 1912087585130297402179 * 2 := rfl
  have hBridge16 : (q11EdgeS004G018082P04AtanReduced - ((q11EdgeS004G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (235968356419702597821) (3824175170260594804358) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1912087585130297402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1912087585130297402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1074027970775000000000 : Int) * (1 : Int) * (1912087585130297402179 : Int) = (537013985387500000000 : Int) * 1912087585130297402179 * 2 := rfl
  have hBridge22 : (q11EdgeS004G018082P04AtanReduced * ((q11EdgeS004G018082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (537013985387500000000) (1912087585130297402179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1912087585130297402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1912087585130297402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1912087585130297402179 + (537013985387500000000 : Int) * 1) * (1912087585130297402179 : Int) = (2449101570517797402179 : Int) * 1 * 1912087585130297402179 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082P04AtanReduced * ((q11EdgeS004G018082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2449101570517797402179) (1912087585130297402179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3824175170260594804358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1912087585130297402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4898203141035594804358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2449101570517797402179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (235968356419702597821 : Int) * 1912087585130297402179 * (4898203141035594804358 : Int) = (235968356419702597821 : Int) * 3824175170260594804358 * (2449101570517797402179 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P04AtanReduced - ((q11EdgeS004G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P04AtanReduced * ((q11EdgeS004G018082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (235968356419702597821) (4898203141035594804358) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082P04AtanRatio = N3.frac (235968356419702597821) (4898203141035594804358) := rfl
  have hInt35 : (4898203141035594804358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4898203141035594804358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (235968356419702597821 : Int) * 4898203141035594804358 = (235968356419702597821 : Int) * 4898203141035594804358 := rfl
  have hBridge38 : ((q11EdgeS004G018082P04AtanReduced - ((q11EdgeS004G018082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P04AtanReduced * ((q11EdgeS004G018082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082P04AtanDown_exact : rdn q11EdgeS004G018082P04AtanRatio = q11EdgeS004G018082P04AtanDown := by
  have hBridge1 : q11EdgeS004G018082P04AtanRatio = N3.frac (235968356419702597821) (4898203141035594804358) := rfl
  have hInt2 : 0 < (4898203141035594804358 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52968393551 : Int) * 4898203141035594804358 ≤ (235968356419702597821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3536799471378186780838 rfl
  have hInt4 : (235968356419702597821 : Int) * 1099511627776 < ((52968393551 : Int)+1) * 4898203141035594804358 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361403669657408023519 rfl
  have hBridge5 : (rdn q11EdgeS004G018082P04AtanRatio) = N3.frac (52968393551) 1099511627776 := root129_rdn_cert (52968393551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52968393551 : Int) * 1099511627776 = (52968393551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082P04AtanRatio) = q11EdgeS004G018082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082P04AtanUp_exact : rup q11EdgeS004G018082P04AtanRatio = q11EdgeS004G018082P04AtanUp := by
  have hBridge1 : q11EdgeS004G018082P04AtanRatio = N3.frac (235968356419702597821) (4898203141035594804358) := rfl
  have hInt2 : 0 < (4898203141035594804358 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52968393552 : Int)-1) * 4898203141035594804358 < (235968356419702597821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3536799471378186780837 rfl
  have hInt4 : (235968356419702597821 : Int) * 1099511627776 ≤ (52968393552 : Int) * 4898203141035594804358 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1361403669657408023520 rfl
  have hBridge5 : (rup q11EdgeS004G018082P04AtanRatio) = N3.frac (52968393552) 1099511627776 := root129_rup_cert (52968393552 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P04AtanUp = N3.frac (3310524597) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52968393552 : Int) * 68719476736 = (3310524597 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082P04AtanRatio) = q11EdgeS004G018082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082P04AtanH0 : Rat := ((8940583727143045380145441579428426696184383024702036134898745336274513982598780136727854801465689421557696616666888123337253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G018082P04AtanH1 : Rat := ((2463635402018466693154354322843733844833111653152780234455009669019717503626809009205319911348435387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G018082P04AtanH2 : Rat := ((1222398943457842822459482342347863920114505730973800953372369859384073877093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G018082P04AtanH3 : Rat := ((144427987594864472005403803141337981869469589489535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G018082P04AtanH4 : Rat := ((13272933159322558356261527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G018082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P04AtanP1 : Rat := ((2805650715373618389601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082P04AtanP2 : Rat := ((7871675936676496628981979130478044624939201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082P04AtanP3 : Rat := ((22085173222925710377720395392167556420541573407235913320155648801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082P04AtanP4 : Rat := ((61963282052051800566742778287100437626969929395838476953054928465183521354692946518401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082P04AtanP5 : Rat := ((173847326616236423131799421507868674046544140430864591873975424112928934945470155850271298908753601333548001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082P04AtanP6 : Rat := ((487754876286634809375572903140121448301901808025980656126544761646914115772870321410157755105908112917532931664820085189252737601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082P04AtanH6_exact : hsum (-q11EdgeS004G018082P04AtanDown ^ 2) 6 0 = q11EdgeS004G018082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge8 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (-2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082P04AtanH5_exact : hsum (-q11EdgeS004G018082P04AtanDown ^ 2) 5 1 = q11EdgeS004G018082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge8 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (-2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2805650715373618389601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH6)) = q11EdgeS004G018082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P04AtanDown ^ 2) 5 0 q11EdgeS004G018082P04AtanH6 q11EdgeS004G018082P04AtanH5 q11EdgeS004G018082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a8270ee02c20518 : q11EdgeS004G018082P04AtanH4 = N3.frac (13272933159322558356261527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanH4_exact : hsum (-q11EdgeS004G018082P04AtanDown ^ 2) 4 2 = q11EdgeS004G018082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge8 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (-2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P04AtanH4 = N3.frac (13272933159322558356261527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a8270ee02c20518
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2805650715373618389601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2805650715373618389601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH5) = N3.frac (-2805650715373618389601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2805650715373618389601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272933159322558356261527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH5)) = N3.frac (13272933159322558356261527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272933159322558356261527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272933159322558356261527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH5)) = q11EdgeS004G018082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P04AtanDown ^ 2) 4 1 q11EdgeS004G018082P04AtanH5 q11EdgeS004G018082P04AtanH4 q11EdgeS004G018082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a03e0b96a65a0416 : q11EdgeS004G018082P04AtanH3 = N3.frac (144427987594864472005403803141337981869469589489535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanH3_exact : hsum (-q11EdgeS004G018082P04AtanDown ^ 2) 3 3 = q11EdgeS004G018082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge8 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (-2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P04AtanH3 = N3.frac (144427987594864472005403803141337981869469589489535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a03e0b96a65a0416
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P04AtanH4 = N3.frac (13272933159322558356261527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a8270ee02c20518
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2805650715373618389601 : Int) * (13272933159322558356261527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-37239214413559556680142185367719582352533180727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH4) = N3.frac (-37239214413559556680142185367719582352533180727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-37239214413559556680142185367719582352533180727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144427987594864472005403803141337981869469589489535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH4)) = N3.frac (144427987594864472005403803141337981869469589489535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144427987594864472005403803141337981869469589489535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144427987594864472005403803141337981869469589489535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH4)) = q11EdgeS004G018082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P04AtanDown ^ 2) 3 2 q11EdgeS004G018082P04AtanH4 q11EdgeS004G018082P04AtanH3 q11EdgeS004G018082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_51b6dd04af5b05f6 : q11EdgeS004G018082P04AtanH2 = N3.frac (1222398943457842822459482342347863920114505730973800953372369859384073877093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanH2_exact : hsum (-q11EdgeS004G018082P04AtanDown ^ 2) 2 4 = q11EdgeS004G018082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge8 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (-2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P04AtanH2 = N3.frac (1222398943457842822459482342347863920114505730973800953372369859384073877093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51b6dd04af5b05f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P04AtanH3 = N3.frac (144427987594864472005403803141337981869469589489535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a03e0b96a65a0416
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2805650715373618389601 : Int) * (144427987594864472005403803141337981869469589489535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-405214486715503588348565133395722270788121912200596921180647622342325535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH3) = N3.frac (-405214486715503588348565133395722270788121912200596921180647622342325535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-405214486715503588348565133395722270788121912200596921180647622342325535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222398943457842822459482342347863920114505730973800953372369859384073877093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH3)) = N3.frac (1222398943457842822459482342347863920114505730973800953372369859384073877093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222398943457842822459482342347863920114505730973800953372369859384073877093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222398943457842822459482342347863920114505730973800953372369859384073877093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH3)) = q11EdgeS004G018082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P04AtanDown ^ 2) 2 3 q11EdgeS004G018082P04AtanH3 q11EdgeS004G018082P04AtanH2 q11EdgeS004G018082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d2cd4fe7ed8207e0 : q11EdgeS004G018082P04AtanH1 = N3.frac (2463635402018466693154354322843733844833111653152780234455009669019717503626809009205319911348435387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanH1_exact : hsum (-q11EdgeS004G018082P04AtanDown ^ 2) 1 5 = q11EdgeS004G018082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge8 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (-2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P04AtanH1 = N3.frac (2463635402018466693154354322843733844833111653152780234455009669019717503626809009205319911348435387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2cd4fe7ed8207e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P04AtanH2 = N3.frac (1222398943457842822459482342347863920114505730973800953372369859384073877093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51b6dd04af5b05f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2805650715373618389601 : Int) * (1222398943457842822459482342347863920114505730973800953372369859384073877093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3429624470184452011895747782098847533012070169153714833823388014946279649830826071201299063309893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH2) = N3.frac (-3429624470184452011895747782098847533012070169153714833823388014946279649830826071201299063309893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3429624470184452011895747782098847533012070169153714833823388014946279649830826071201299063309893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463635402018466693154354322843733844833111653152780234455009669019717503626809009205319911348435387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH2)) = N3.frac (2463635402018466693154354322843733844833111653152780234455009669019717503626809009205319911348435387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463635402018466693154354322843733844833111653152780234455009669019717503626809009205319911348435387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463635402018466693154354322843733844833111653152780234455009669019717503626809009205319911348435387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH2)) = q11EdgeS004G018082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P04AtanDown ^ 2) 1 4 q11EdgeS004G018082P04AtanH2 q11EdgeS004G018082P04AtanH1 q11EdgeS004G018082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_35e179b74fdd771c : q11EdgeS004G018082P04AtanH0 = N3.frac (8940583727143045380145441579428426696184383024702036134898745336274513982598780136727854801465689421557696616666888123337253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanH0_exact : hsum (-q11EdgeS004G018082P04AtanDown ^ 2) 0 6 = q11EdgeS004G018082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge8 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (-2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P04AtanH0 = N3.frac (8940583727143045380145441579428426696184383024702036134898745336274513982598780136727854801465689421557696616666888123337253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35e179b74fdd771c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P04AtanH1 = N3.frac (2463635402018466693154354322843733844833111653152780234455009669019717503626809009205319911348435387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2cd4fe7ed8207e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2805650715373618389601 : Int) * (2463635402018466693154354322843733844833111653152780234455009669019717503626809009205319911348435387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6912100428092883012318351562009448368047547451223337059489334138830027689574602663866347649988164367707874218681941210587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH1) = N3.frac (-6912100428092883012318351562009448368047547451223337059489334138830027689574602663866347649988164367707874218681941210587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6912100428092883012318351562009448368047547451223337059489334138830027689574602663866347649988164367707874218681941210587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940583727143045380145441579428426696184383024702036134898745336274513982598780136727854801465689421557696616666888123337253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH1)) = N3.frac (8940583727143045380145441579428426696184383024702036134898745336274513982598780136727854801465689421557696616666888123337253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940583727143045380145441579428426696184383024702036134898745336274513982598780136727854801465689421557696616666888123337253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940583727143045380145441579428426696184383024702036134898745336274513982598780136727854801465689421557696616666888123337253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P04AtanDown ^ 2)) * q11EdgeS004G018082P04AtanH1)) = q11EdgeS004G018082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P04AtanDown ^ 2) 0 5 q11EdgeS004G018082P04AtanH1 q11EdgeS004G018082P04AtanH0 q11EdgeS004G018082P04AtanH1_exact hBridge33
theorem q11EdgeS004G018082P04AtanP0_exact : (q11EdgeS004G018082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G018082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cbbf7fe2c5d774b8 : q11EdgeS004G018082P04AtanP1 = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanP1_exact : (q11EdgeS004G018082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G018082P04AtanP1 = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbbf7fe2c5d774b8
  have hBridge2 : q11EdgeS004G018082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge10 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2805650715373618389601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P04AtanP0 * (q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2805650715373618389601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2805650715373618389601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P04AtanP0 * (q11EdgeS004G018082P04AtanDown ^ 2)) = q11EdgeS004G018082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04AtanDown ^ 2) 0 q11EdgeS004G018082P04AtanP0 q11EdgeS004G018082P04AtanP1 q11EdgeS004G018082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_390e1037f6441175 : q11EdgeS004G018082P04AtanP2 = N3.frac (7871675936676496628981979130478044624939201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanP2_exact : (q11EdgeS004G018082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G018082P04AtanP2 = N3.frac (7871675936676496628981979130478044624939201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_390e1037f6441175
  have hBridge2 : q11EdgeS004G018082P04AtanP1 = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbbf7fe2c5d774b8
  have hBridge3 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge10 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2805650715373618389601 : Int) * (2805650715373618389601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7871675936676496628981979130478044624939201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P04AtanP1 * (q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (7871675936676496628981979130478044624939201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7871675936676496628981979130478044624939201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7871675936676496628981979130478044624939201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P04AtanP1 * (q11EdgeS004G018082P04AtanDown ^ 2)) = q11EdgeS004G018082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04AtanDown ^ 2) 1 q11EdgeS004G018082P04AtanP1 q11EdgeS004G018082P04AtanP2 q11EdgeS004G018082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9cc78ce0f094a064 : q11EdgeS004G018082P04AtanP3 = N3.frac (22085173222925710377720395392167556420541573407235913320155648801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanP3_exact : (q11EdgeS004G018082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G018082P04AtanP3 = N3.frac (22085173222925710377720395392167556420541573407235913320155648801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cc78ce0f094a064
  have hBridge2 : q11EdgeS004G018082P04AtanP2 = N3.frac (7871675936676496628981979130478044624939201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_390e1037f6441175
  have hBridge3 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge10 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7871675936676496628981979130478044624939201 : Int) * (2805650715373618389601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (22085173222925710377720395392167556420541573407235913320155648801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P04AtanP2 * (q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (22085173222925710377720395392167556420541573407235913320155648801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22085173222925710377720395392167556420541573407235913320155648801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (22085173222925710377720395392167556420541573407235913320155648801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P04AtanP2 * (q11EdgeS004G018082P04AtanDown ^ 2)) = q11EdgeS004G018082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04AtanDown ^ 2) 2 q11EdgeS004G018082P04AtanP2 q11EdgeS004G018082P04AtanP3 q11EdgeS004G018082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_536823f743e0f6a9 : q11EdgeS004G018082P04AtanP4 = N3.frac (61963282052051800566742778287100437626969929395838476953054928465183521354692946518401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanP4_exact : (q11EdgeS004G018082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G018082P04AtanP4 = N3.frac (61963282052051800566742778287100437626969929395838476953054928465183521354692946518401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_536823f743e0f6a9
  have hBridge2 : q11EdgeS004G018082P04AtanP3 = N3.frac (22085173222925710377720395392167556420541573407235913320155648801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cc78ce0f094a064
  have hBridge3 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge10 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22085173222925710377720395392167556420541573407235913320155648801 : Int) * (2805650715373618389601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (61963282052051800566742778287100437626969929395838476953054928465183521354692946518401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P04AtanP3 * (q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (61963282052051800566742778287100437626969929395838476953054928465183521354692946518401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61963282052051800566742778287100437626969929395838476953054928465183521354692946518401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (61963282052051800566742778287100437626969929395838476953054928465183521354692946518401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P04AtanP3 * (q11EdgeS004G018082P04AtanDown ^ 2)) = q11EdgeS004G018082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04AtanDown ^ 2) 3 q11EdgeS004G018082P04AtanP3 q11EdgeS004G018082P04AtanP4 q11EdgeS004G018082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4851957d35419b02 : q11EdgeS004G018082P04AtanP5 = N3.frac (173847326616236423131799421507868674046544140430864591873975424112928934945470155850271298908753601333548001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanP5_exact : (q11EdgeS004G018082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G018082P04AtanP5 = N3.frac (173847326616236423131799421507868674046544140430864591873975424112928934945470155850271298908753601333548001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4851957d35419b02
  have hBridge2 : q11EdgeS004G018082P04AtanP4 = N3.frac (61963282052051800566742778287100437626969929395838476953054928465183521354692946518401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_536823f743e0f6a9
  have hBridge3 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge10 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61963282052051800566742778287100437626969929395838476953054928465183521354692946518401 : Int) * (2805650715373618389601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (173847326616236423131799421507868674046544140430864591873975424112928934945470155850271298908753601333548001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P04AtanP4 * (q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (173847326616236423131799421507868674046544140430864591873975424112928934945470155850271298908753601333548001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173847326616236423131799421507868674046544140430864591873975424112928934945470155850271298908753601333548001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (173847326616236423131799421507868674046544140430864591873975424112928934945470155850271298908753601333548001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P04AtanP4 * (q11EdgeS004G018082P04AtanDown ^ 2)) = q11EdgeS004G018082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04AtanDown ^ 2) 4 q11EdgeS004G018082P04AtanP4 q11EdgeS004G018082P04AtanP5 q11EdgeS004G018082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2fcda6e599273dd3 : q11EdgeS004G018082P04AtanP6 = N3.frac (487754876286634809375572903140121448301901808025980656126544761646914115772870321410157755105908112917532931664820085189252737601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanP6_exact : (q11EdgeS004G018082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G018082P04AtanP6 = N3.frac (487754876286634809375572903140121448301901808025980656126544761646914115772870321410157755105908112917532931664820085189252737601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2fcda6e599273dd3
  have hBridge2 : q11EdgeS004G018082P04AtanP5 = N3.frac (173847326616236423131799421507868674046544140430864591873975424112928934945470155850271298908753601333548001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4851957d35419b02
  have hBridge3 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52968393551 : Int) * (52968393551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2805650715373618389601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P04AtanDown ^ 2) = (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanDown) := pow_two q11EdgeS004G018082P04AtanDown
  have hBridge10 : (q11EdgeS004G018082P04AtanDown ^ 2) = N3.frac (2805650715373618389601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (173847326616236423131799421507868674046544140430864591873975424112928934945470155850271298908753601333548001 : Int) * (2805650715373618389601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (487754876286634809375572903140121448301901808025980656126544761646914115772870321410157755105908112917532931664820085189252737601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P04AtanP5 * (q11EdgeS004G018082P04AtanDown ^ 2)) = N3.frac (487754876286634809375572903140121448301901808025980656126544761646914115772870321410157755105908112917532931664820085189252737601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (487754876286634809375572903140121448301901808025980656126544761646914115772870321410157755105908112917532931664820085189252737601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (487754876286634809375572903140121448301901808025980656126544761646914115772870321410157755105908112917532931664820085189252737601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P04AtanP5 * (q11EdgeS004G018082P04AtanDown ^ 2)) = q11EdgeS004G018082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P04AtanDown ^ 2) 5 q11EdgeS004G018082P04AtanP5 q11EdgeS004G018082P04AtanP6 q11EdgeS004G018082P04AtanP5_exact hBridge19
def q11EdgeS004G018082P04AtanSeries : QI := ⟨((7442617190523267024425872813190603826360203451713572340730849301944133196263259450251767799416679479761259700510494105546882222515104995396114545851149310457849 : Rat) / (45045 * 2 ^ 520)), ((7442617190663886366915510931191833020015222618305684985194455838335239138628058115854382019230180641627558718161223338758489731548541114282427360180323176712199 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G018082P04AtanShifted : QI := ⟨((7546261713968949938168509198381156281708968136451525664891426155440521196988189914430580275040952730665323558291316228454265342323826742807044066986243990350846801843294444713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1509252342796472088743096876818060191029612135959956609327153742153369580936026911659273567981243045337704706606793954832128162787098698676449666788970475552099496067972751531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G018082P04AtanPositive : QI := ⟨((3123022252895627297251496848755019500356274426826428702250402723181153849900913418862447621558734424959630658592776664049917680304847720404971087606752513276597487878456450901 : Rat) / (859165191650390625 * 2 ^ 520)), ((15615111264491546991878184369450583030487836742427200494902155491714100883917649168015970846088458903483711718360947042335394718479168324299364800652925657557681709651483288407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G018082P04AtanValue : QI := ⟨((582197707185 : Rat) / 549755813888), ((291098853593 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c807ebdf6bb48ea0 : q11EdgeS004G018082P04AtanSeries.lo = N3.frac (7442617190523267024425872813190603826360203451713572340730849301944133196263259450251767799416679479761259700510494105546882222515104995396114545851149310457849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b400dcf4837c896 : q11EdgeS004G018082P04AtanSeries.hi = N3.frac (7442617190663886366915510931191833020015222618305684985194455838335239138628058115854382019230180641627558718161223338758489731548541114282427360180323176712199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanSeries_exact : atser q11EdgeS004G018082P04AtanRatio = q11EdgeS004G018082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082P04AtanRatio q11EdgeS004G018082P04AtanDown q11EdgeS004G018082P04AtanUp q11EdgeS004G018082P04AtanH0 q11EdgeS004G018082P04AtanP6 q11EdgeS004G018082P04AtanSeries
    q11EdgeS004G018082P04AtanDown_exact q11EdgeS004G018082P04AtanUp_exact q11EdgeS004G018082P04AtanH0_exact q11EdgeS004G018082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P04AtanDown = N3.frac (52968393551) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082P04AtanUp = N3.frac (3310524597) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G018082P04AtanH0 = N3.frac (8940583727143045380145441579428426696184383024702036134898745336274513982598780136727854801465689421557696616666888123337253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35e179b74fdd771c
  have hBridge7 : q11EdgeS004G018082P04AtanP6 = N3.frac (487754876286634809375572903140121448301901808025980656126544761646914115772870321410157755105908112917532931664820085189252737601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2fcda6e599273dd3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52968393551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52968393551 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G018082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (52968393551 : Int) * (8940583727143045380145441579428426696184383024702036134898745336274513982598780136727854801465689421557696616666888123337253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (473568357434979228568196151197843930880249110112541204504339668507914292801544552014722602508019608904605617844672915987415444403255403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanH0) = N3.frac (473568357434979228568196151197843930880249110112541204504339668507914292801544552014722602508019608904605617844672915987415444403255403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52968393551 : Int) * (487754876286634809375572903140121448301901808025980656126544761646914115772870321410157755105908112917532931664820085189252737601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25835592243569790064421210099617556571591235629278593826424022192731237788954571713341097261444420610259631132424979893913685320853903611151 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanP6) = N3.frac (25835592243569790064421210099617556571591235629278593826424022192731237788954571713341097261444420610259631132424979893913685320853903611151) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25835592243569790064421210099617556571591235629278593826424022192731237788954571713341097261444420610259631132424979893913685320853903611151 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25835592243569790064421210099617556571591235629278593826424022192731237788954571713341097261444420610259631132424979893913685320853903611151 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanP6) / (13 : Rat)) = N3.frac (25835592243569790064421210099617556571591235629278593826424022192731237788954571713341097261444420610259631132424979893913685320853903611151) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((473568357434979228568196151197843930880249110112541204504339668507914292801544552014722602508019608904605617844672915987415444403255403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25835592243569790064421210099617556571591235629278593826424022192731237788954571713341097261444420610259631132424979893913685320853903611151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7442617190523267024425872813190603826360203451713572340730849301944133196263259450251767799416679479761259700510494105546882222515104995396114545851149310457849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanH0) - ((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanP6) / (13 : Rat))) = N3.frac (7442617190523267024425872813190603826360203451713572340730849301944133196263259450251767799416679479761259700510494105546882222515104995396114545851149310457849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((473568357434979228568196151197843930880249110112541204504339668507914292801544552014722602508019608904605617844672915987415444403255403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25835592243569790064421210099617556571591235629278593826424022192731237788954571713341097261444420610259631132424979893913685320853903611151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7442617190523267203466527061129248972799189442063239381858112212844788413381733245879245676871861453215063722320328934646125970220215660217953819368701335734279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanH0) + ((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanP6) / (13 : Rat))) = N3.frac (7442617190523267203466527061129248972799189442063239381858112212844788413381733245879245676871861453215063722320328934646125970220215660217953819368701335734279) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3310524597 : Int) * 1099511627776 - (52968393551 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G018082P04AtanUp - q11EdgeS004G018082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7442617190523267203466527061129248972799189442063239381858112212844788413381733245879245676871861453215063722320328934646125970220215660217953819368701335734279 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7442617190663886366915510931191833020015222618305684985194455838335239138628058115854382019230180641627558718161223338758489731548541114282427360180323176712199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanH0) + ((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P04AtanUp - q11EdgeS004G018082P04AtanDown)) = N3.frac (7442617190663886366915510931191833020015222618305684985194455838335239138628058115854382019230180641627558718161223338758489731548541114282427360180323176712199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G018082P04AtanSeries.lo = N3.frac (7442617190523267024425872813190603826360203451713572340730849301944133196263259450251767799416679479761259700510494105546882222515104995396114545851149310457849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c807ebdf6bb48ea0
  have hBridge52 : q11EdgeS004G018082P04AtanSeries.hi = N3.frac (7442617190663886366915510931191833020015222618305684985194455838335239138628058115854382019230180641627558718161223338758489731548541114282427360180323176712199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b400dcf4837c896
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7442617190523267024425872813190603826360203451713572340730849301944133196263259450251767799416679479761259700510494105546882222515104995396114545851149310457849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7442617190523267024425872813190603826360203451713572340730849301944133196263259450251767799416679479761259700510494105546882222515104995396114545851149310457849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanH0) - ((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanP6) / (13 : Rat))) = q11EdgeS004G018082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7442617190663886366915510931191833020015222618305684985194455838335239138628058115854382019230180641627558718161223338758489731548541114282427360180323176712199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7442617190663886366915510931191833020015222618305684985194455838335239138628058115854382019230180641627558718161223338758489731548541114282427360180323176712199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanH0) + ((q11EdgeS004G018082P04AtanDown * q11EdgeS004G018082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P04AtanUp - q11EdgeS004G018082P04AtanDown)) = q11EdgeS004G018082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad225037b2465623 : q11EdgeS004G018082P04AtanShifted.lo = N3.frac (7546261713968949938168509198381156281708968136451525664891426155440521196988189914430580275040952730665323558291316228454265342323826742807044066986243990350846801843294444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c5c145b101c6b77 : q11EdgeS004G018082P04AtanShifted.hi = N3.frac (1509252342796472088743096876818060191029612135959956609327153742153369580936026911659273567981243045337704706606793954832128162787098698676449666788970475552099496067972751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanShifted_exact : atanS q11EdgeS004G018082P04AtanReduced = q11EdgeS004G018082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082P04AtanReduced q11EdgeS004G018082P04AtanRatio q11EdgeS004G018082P04AtanIndex q11EdgeS004G018082P04AtanSeries q11EdgeS004G018082P04AtanShifted
    q11EdgeS004G018082P04AtanIndex_exact q11EdgeS004G018082P04AtanRatio_exact q11EdgeS004G018082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082P04AtanSeries.lo = N3.frac (7442617190523267024425872813190603826360203451713572340730849301944133196263259450251767799416679479761259700510494105546882222515104995396114545851149310457849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c807ebdf6bb48ea0
  have hBridge9 : q11EdgeS004G018082P04AtanSeries.hi = N3.frac (7442617190663886366915510931191833020015222618305684985194455838335239138628058115854382019230180641627558718161223338758489731548541114282427360180323176712199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b400dcf4837c896
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7442617190523267024425872813190603826360203451713572340730849301944133196263259450251767799416679479761259700510494105546882222515104995396114545851149310457849 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7546261713968949938168509198381156281708968136451525664891426155440521196988189914430580275040952730665323558291316228454265342323826742807044066986243990350846801843294444713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G018082P04AtanSeries.lo) = N3.frac (7546261713968949938168509198381156281708968136451525664891426155440521196988189914430580275040952730665323558291316228454265342323826742807044066986243990350846801843294444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7442617190663886366915510931191833020015222618305684985194455838335239138628058115854382019230180641627558718161223338758489731548541114282427360180323176712199 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1509252342796472088743096876818060191029612135959956609327153742153369580936026911659273567981243045337704706606793954832128162787098698676449666788970475552099496067972751531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G018082P04AtanSeries.hi) = N3.frac (1509252342796472088743096876818060191029612135959956609327153742153369580936026911659273567981243045337704706606793954832128162787098698676449666788970475552099496067972751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082P04AtanShifted.lo = N3.frac (7546261713968949938168509198381156281708968136451525664891426155440521196988189914430580275040952730665323558291316228454265342323826742807044066986243990350846801843294444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad225037b2465623
  have hBridge21 : q11EdgeS004G018082P04AtanShifted.hi = N3.frac (1509252342796472088743096876818060191029612135959956609327153742153369580936026911659273567981243045337704706606793954832128162787098698676449666788970475552099496067972751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c5c145b101c6b77
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7546261713968949938168509198381156281708968136451525664891426155440521196988189914430580275040952730665323558291316228454265342323826742807044066986243990350846801843294444713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7546261713968949938168509198381156281708968136451525664891426155440521196988189914430580275040952730665323558291316228454265342323826742807044066986243990350846801843294444713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G018082P04AtanSeries.lo) = q11EdgeS004G018082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1509252342796472088743096876818060191029612135959956609327153742153369580936026911659273567981243045337704706606793954832128162787098698676449666788970475552099496067972751531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1509252342796472088743096876818060191029612135959956609327153742153369580936026911659273567981243045337704706606793954832128162787098698676449666788970475552099496067972751531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G018082P04AtanSeries.hi) = q11EdgeS004G018082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b0614a512ed35d41 : q11EdgeS004G018082P04AtanPositive.lo = N3.frac (3123022252895627297251496848755019500356274426826428702250402723181153849900913418862447621558734424959630658592776664049917680304847720404971087606752513276597487878456450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e264ff13fb7176f3 : q11EdgeS004G018082P04AtanPositive.hi = N3.frac (15615111264491546991878184369450583030487836742427200494902155491714100883917649168015970846088458903483711718360947042335394718479168324299364800652925657557681709651483288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P04AtanPositive_exact : atanP q11EdgeS004G018082P04AtanMagnitude = q11EdgeS004G018082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082P04AtanMagnitude q11EdgeS004G018082P04AtanReduced q11EdgeS004G018082P04AtanShifted q11EdgeS004G018082P04AtanPositive
    q11EdgeS004G018082P04AtanReduced_exact q11EdgeS004G018082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P04AtanMagnitude = N3.frac (1912087585130297402179) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (1 : Int) * 1074027970775000000000 < (1912087585130297402179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 838059614355297402178 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082P04AtanShifted.lo = N3.frac (7546261713968949938168509198381156281708968136451525664891426155440521196988189914430580275040952730665323558291316228454265342323826742807044066986243990350846801843294444713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad225037b2465623
  have hBridge24 : q11EdgeS004G018082P04AtanShifted.hi = N3.frac (1509252342796472088743096876818060191029612135959956609327153742153369580936026911659273567981243045337704706606793954832128162787098698676449666788970475552099496067972751531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c5c145b101c6b77
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1509252342796472088743096876818060191029612135959956609327153742153369580936026911659273567981243045337704706606793954832128162787098698676449666788970475552099496067972751531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3123022252895627297251496848755019500356274426826428702250402723181153849900913418862447621558734424959630658592776664049917680304847720404971087606752513276597487878456450901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P04AtanShifted.hi) = N3.frac (3123022252895627297251496848755019500356274426826428702250402723181153849900913418862447621558734424959630658592776664049917680304847720404971087606752513276597487878456450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7546261713968949938168509198381156281708968136451525664891426155440521196988189914430580275040952730665323558291316228454265342323826742807044066986243990350846801843294444713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15615111264491546991878184369450583030487836742427200494902155491714100883917649168015970846088458903483711718360947042335394718479168324299364800652925657557681709651483288407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P04AtanShifted.lo) = N3.frac (15615111264491546991878184369450583030487836742427200494902155491714100883917649168015970846088458903483711718360947042335394718479168324299364800652925657557681709651483288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082P04AtanPositive.lo = N3.frac (3123022252895627297251496848755019500356274426826428702250402723181153849900913418862447621558734424959630658592776664049917680304847720404971087606752513276597487878456450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0614a512ed35d41
  have hBridge46 : q11EdgeS004G018082P04AtanPositive.hi = N3.frac (15615111264491546991878184369450583030487836742427200494902155491714100883917649168015970846088458903483711718360947042335394718479168324299364800652925657557681709651483288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e264ff13fb7176f3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3123022252895627297251496848755019500356274426826428702250402723181153849900913418862447621558734424959630658592776664049917680304847720404971087606752513276597487878456450901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3123022252895627297251496848755019500356274426826428702250402723181153849900913418862447621558734424959630658592776664049917680304847720404971087606752513276597487878456450901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P04AtanShifted.hi) = q11EdgeS004G018082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15615111264491546991878184369450583030487836742427200494902155491714100883917649168015970846088458903483711718360947042335394718479168324299364800652925657557681709651483288407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15615111264491546991878184369450583030487836742427200494902155491714100883917649168015970846088458903483711718360947042335394718479168324299364800652925657557681709651483288407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P04AtanShifted.lo) = q11EdgeS004G018082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082P04AtanValue_exact : atanI q11EdgeS004G018082P04AtanArgument = q11EdgeS004G018082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082P04AtanArgument q11EdgeS004G018082P04AtanMagnitude q11EdgeS004G018082P04AtanPositive q11EdgeS004G018082P04AtanValue
    q11EdgeS004G018082P04AtanMagnitude_exact q11EdgeS004G018082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P04AtanArgument = N3.frac (1912087585130297402179) (1074027970775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1074027970775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1074027970774999999999 rfl
  have hInt7 : (0 : Int) * 1074027970775000000000 ≤ (1912087585130297402179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1912087585130297402179 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P04AtanPositive.lo = N3.frac (3123022252895627297251496848755019500356274426826428702250402723181153849900913418862447621558734424959630658592776664049917680304847720404971087606752513276597487878456450901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0614a512ed35d41
  have hBridge10 : q11EdgeS004G018082P04AtanPositive.hi = N3.frac (15615111264491546991878184369450583030487836742427200494902155491714100883917649168015970846088458903483711718360947042335394718479168324299364800652925657557681709651483288407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e264ff13fb7176f3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1164395414370 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3123022252895627297251496848755019500356274426826428702250402723181153849900913418862447621558734424959630658592776664049917680304847720404971087606752513276597487878456450901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1508538165137002839514991229179847826545833114535410361614711837944845378136088571058318246964208187975878617554493081821766784251404394210299684914187415994081172486331826176 rfl
  have hInt13 : (3123022252895627297251496848755019500356274426826428702250402723181153849900913418862447621558734424959630658592776664049917680304847720404971087606752513276597487878456450901 : Int) * 1099511627776 < ((1164395414370 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1440459433516631371179891368692136249686139704744786707230785355572961559044882735436019779212198867201355196176025786150437042170783756391443985591081422405918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G018082P04AtanPositive.lo) = N3.frac (1164395414370) 1099511627776 := root129_rdn_cert (1164395414370 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1164395414372 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15615111264491546991878184369450583030487836742427200494902155491714100883917649168015970846088458903483711718360947042335394718479168324299364800652925657557681709651483288407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7542709696732035566321408363716195912201637664120178427206824358497601451852374572582722671340811635870216220482056569825981354875475623191037220352589959805000089241839992831 rfl
  have hInt17 : (15615111264491546991878184369450583030487836742427200494902155491714100883917649168015970846088458903483711718360947042335394718479168324299364800652925657557681709651483288407 : Int) * 1099511627776 ≤ (1164395414372 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7202278296536135487153004625643724468958226432280806917020661609091433234052481959888967459541223640015952848170537770035037777235465129817681132173754232194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G018082P04AtanPositive.hi) = N3.frac (1164395414372) 1099511627776 := root129_rup_cert (1164395414372 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082P04AtanValue.lo = N3.frac (582197707185) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G018082P04AtanValue.hi = N3.frac (291098853593) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1164395414370 : Int) * 549755813888 = (582197707185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082P04AtanPositive.lo) = q11EdgeS004G018082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1164395414372 : Int) * 274877906944 = (291098853593 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082P04AtanPositive.hi) = q11EdgeS004G018082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082P04 : EV := ⟨⟨((18653509069 : Rat) / 549755813888), ((37307018141 : Rat) / 1099511627776)⟩, ⟨((946576045699 : Rat) / 2199023255552), ((946576045701 : Rat) / 2199023255552)⟩, ⟨((582197707185 : Rat) / 549755813888), ((291098853593 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G018082P04AtU_exact : edge q11EdgeS004G018082P04U q11EdgeS004G018082Y = q11EdgeS004G018082P04 := by
  refine q11Edge082_exact q11EdgeS004G018082P04U q11EdgeS004G018082Y q11EdgeS004G018082P04LogArgument q11EdgeS004G018082P04AtanArgument q11EdgeS004G018082P04LogValue q11EdgeS004G018082P04AtanValue q11EdgeS004G018082P04
    q11EdgeS004G018082P04LogArgument_exact q11EdgeS004G018082P04AtanArgument_exact q11EdgeS004G018082P04LogValue_exact q11EdgeS004G018082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P04U = N3.frac (1912087585130297402179) (1425974688813266605000) := rfl
  have hBridge5 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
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
  have hInt17 : 0 < (1425974688813266605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425974688813266604999 rfl
  have hInt18 : (0 : Int) * 1425974688813266605000 ≤ (1912087585130297402179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1912087585130297402179 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082P04LogValue.lo = N3.frac (946576045699) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082P04LogValue.hi = N3.frac (946576045701) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (946576045699 : Int) * (2199023255552 : Int) = (946576045699 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.lo) = N3.frac (946576045699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (946576045701 : Int) * (2199023255552 : Int) = (946576045701 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.hi) = N3.frac (946576045701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082P04AtanValue.lo = N3.frac (582197707185) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G018082P04AtanValue.hi = N3.frac (291098853593) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((946576045699 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1252447209853 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1252447209853) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1912087585130297402179 : Int) * (-1252447209853 : Int) * (3135751502528899645134822440960000 : Int) = (-2394788760991001592815182752469687 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2394788760991001592815182752469687) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (582197707185 : Int) * (2449805861350702847761580032 : Int) = (1954051943868009960994921875 : Int) * 285194937762653321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082P04AtanValue.lo) = N3.frac (1954051943868009960994921875) (2449805861350702847761580032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2449805861350702847761580032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2394788760991001592815182752469687 : Int) * 2449805861350702847761580032 + (1954051943868009960994921875 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (106397727160051157258317247530313 : Int) * 3135751502528899645134822440960000 * 2449805861350702847761580032 := rfl
  have hBridge57 : ((q11EdgeS004G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P04AtanValue.lo)) = N3.frac (106397727160051157258317247530313) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((946576045701 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1252447209851 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1252447209851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1912087585130297402179 : Int) * (-1252447209851 : Int) * (3135751502528899645134822440960000 : Int) = (-2394788760987177417644922157665329 : Int) * 1425974688813266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2394788760987177417644922157665329) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1224902930675351423880790016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (291098853593 : Int) * (1224902930675351423880790016 : Int) = (977025971935683149201796875 : Int) * 285194937762653321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082P04AtanValue.hi) = N3.frac (977025971935683149201796875) (1224902930675351423880790016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1224902930675351423880790016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3135751502528899645134822440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2394788760987177417644922157665329 : Int) * 1224902930675351423880790016 + (977025971935683149201796875 : Int) * 3135751502528899645134822440960000) * (3135751502528899645134822440960000 : Int) = (106397727168171444311677842334671 : Int) * 3135751502528899645134822440960000 * 1224902930675351423880790016 := rfl
  have hBridge77 : ((q11EdgeS004G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P04AtanValue.hi)) = N3.frac (106397727168171444311677842334671) (3135751502528899645134822440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (37307018138 : Int) * 3135751502528899645134822440960000 ≤ (106397727160051157258317247530313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308161666298369886366208400293888 rfl
  have hInt80 : (106397727160051157258317247530313 : Int) * 1099511627776 < ((37307018138 : Int)+1) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2827589836230529758768614040666111 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P04AtanValue.lo))) = N3.frac (37307018138) 1099511627776 := root129_rdn_cert (37307018138 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3135751502528899645134822440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((37307018141 : Int)-1) * 3135751502528899645134822440960000 < (106397727168171444311677842334671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2965008697289456760531796357021695 rfl
  have hInt84 : (106397727168171444311677842334671 : Int) * 1099511627776 ≤ (37307018141 : Int) * 3135751502528899645134822440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170742805239442884603026083938304 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P04AtanValue.hi))) = N3.frac (37307018141) 1099511627776 := root129_rup_cert (37307018141 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082P04.g.lo = N3.frac (18653509069) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (37307018138 : Int) * 549755813888 = (18653509069 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P04AtanValue.lo))) = q11EdgeS004G018082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082P04.g.hi = N3.frac (37307018141) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (37307018141 : Int) * 1099511627776 = (37307018141 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P04AtanValue.hi))) = q11EdgeS004G018082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082P04.l.lo = N3.frac (946576045699) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (946576045699 : Int) * 2199023255552 = (946576045699 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.lo) = q11EdgeS004G018082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082P04.l.hi = N3.frac (946576045701) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (946576045701 : Int) * 2199023255552 = (946576045701 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P04LogValue.hi) = q11EdgeS004G018082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082P04.a.lo = N3.frac (582197707185) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (582197707185 : Int) * 549755813888 = (582197707185 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G018082P04AtanValue.lo = q11EdgeS004G018082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082P04.a.hi = N3.frac (291098853593) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (291098853593 : Int) * 274877906944 = (291098853593 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G018082P04AtanValue.hi = q11EdgeS004G018082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082P04_exact : edge (q11EdgeS004G018082X - pinnedEdge 4) q11EdgeS004G018082Y = q11EdgeS004G018082P04 := by
  rw [q11EdgeS004G018082P04U_exact]
  exact q11EdgeS004G018082P04AtU_exact

end Li2Lean.P0.Q11Data
end
