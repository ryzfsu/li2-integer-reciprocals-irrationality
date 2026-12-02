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
def q11EdgeS004G018082P03U : Rat := ((522583605307988931951 : Rat) / 356493672203316651250)
def q11EdgeS004G018082P03LogArgument : Rat := ((345189629662137473694252771414317708666401 : Rat) / 127087738321005783207049440675514126562500)
def q11EdgeS004G018082P03AtanArgument : Rat := ((522583605307988931951 : Rat) / 268506992693750000000)
theorem q11EdgeS004G018082P03U_exact : q11EdgeS004G018082X - pinnedEdge 3 = q11EdgeS004G018082P03U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (356493672203316651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 32 - (20 : Int) * 1425974688813266605000) * (356493672203316651250 : Int) = (522583605307988931951 : Int) * 1425974688813266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G018082X - pinnedEdge 3) = N3.frac (522583605307988931951) (356493672203316651250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082P03U = N3.frac (522583605307988931951) (356493672203316651250) := rfl
  have hInt9 : (356493672203316651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (356493672203316651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (522583605307988931951 : Int) * 356493672203316651250 = (522583605307988931951 : Int) * 356493672203316651250 := rfl
  have hBridge12 : (q11EdgeS004G018082X - pinnedEdge 3) = q11EdgeS004G018082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082P03LogArgument_exact : q11EdgeS004G018082P03U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082P03LogArgument := by
  have hBridge1 : q11EdgeS004G018082P03U = N3.frac (522583605307988931951) (356493672203316651250) := rfl
  have hInt2 : (356493672203316651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (356493672203316651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (127087738321005783207049440675514126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (522583605307988931951 : Int) * (522583605307988931951 : Int) * (127087738321005783207049440675514126562500 : Int) = (273093624536695957812963708914317708666401 : Int) * 356493672203316651250 * 356493672203316651250 := rfl
  have hBridge6 : (q11EdgeS004G018082P03U * q11EdgeS004G018082P03U) = N3.frac (273093624536695957812963708914317708666401) (127087738321005783207049440675514126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03U ^ 2) = (q11EdgeS004G018082P03U * q11EdgeS004G018082P03U) := pow_two q11EdgeS004G018082P03U
  have hBridge8 : (q11EdgeS004G018082P03U ^ 2) = N3.frac (273093624536695957812963708914317708666401) (127087738321005783207049440675514126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt10 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214805594155000000 : Int) * (214805594155000000 : Int) * (81336152525443701252511642032329041 : Int) = (46141443280282570164025000000000000 : Int) * 285194937762653321 * 285194937762653321 := rfl
  have hBridge14 : (q11EdgeS004G018082Y * q11EdgeS004G018082Y) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G018082Y ^ 2) = (q11EdgeS004G018082Y * q11EdgeS004G018082Y) := pow_two q11EdgeS004G018082Y
  have hBridge16 : (q11EdgeS004G018082Y ^ 2) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := hBridge15.trans hBridge14
  have hInt17 : (127087738321005783207049440675514126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (127087738321005783207049440675514126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((273093624536695957812963708914317708666401 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 127087738321005783207049440675514126562500) * (127087738321005783207049440675514126562500 : Int) = (345189629662137473694252771414317708666401 : Int) * 127087738321005783207049440675514126562500 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082P03U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (345189629662137473694252771414317708666401) (127087738321005783207049440675514126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082P03LogArgument = N3.frac (345189629662137473694252771414317708666401) (127087738321005783207049440675514126562500) := rfl
  have hInt23 : (127087738321005783207049440675514126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (127087738321005783207049440675514126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (345189629662137473694252771414317708666401 : Int) * 127087738321005783207049440675514126562500 = (345189629662137473694252771414317708666401 : Int) * 127087738321005783207049440675514126562500 := rfl
  have hBridge26 : ((q11EdgeS004G018082P03U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082P03AtanArgument_exact : q11EdgeS004G018082P03U / q11EdgeS004G018082Y = q11EdgeS004G018082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G018082P03U = N3.frac (522583605307988931951) (356493672203316651250) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (356493672203316651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268506992693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (522583605307988931951 : Int) * 285194937762653321 * (268506992693750000000 : Int) = (522583605307988931951 : Int) * 356493672203316651250 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082P03U / q11EdgeS004G018082Y) = N3.frac (522583605307988931951) (268506992693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082P03AtanArgument = N3.frac (522583605307988931951) (268506992693750000000) := rfl
  have hInt10 : (268506992693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (268506992693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (522583605307988931951 : Int) * 268506992693750000000 = (522583605307988931951 : Int) * 268506992693750000000 := rfl
  have hBridge13 : (q11EdgeS004G018082P03U / q11EdgeS004G018082Y) = q11EdgeS004G018082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082P03LogK : Int := 2
def q11EdgeS004G018082P03LogDown : Rat := ((186652552311 : Rat) / 274877906944)
def q11EdgeS004G018082P03LogUp : Rat := ((746610209245 : Rat) / 1099511627776)
def q11EdgeS004G018082P03LogY : Rat := ((-88225354633 : Rat) / 461530459255)
theorem q11EdgeS004G018082P03LogK_exact : logRed q11EdgeS004G018082P03LogArgument = q11EdgeS004G018082P03LogK := by
  have hBridge1 : q11EdgeS004G018082P03LogArgument = N3.frac (345189629662137473694252771414317708666401) (127087738321005783207049440675514126562500) := rfl
  have hInt2 : (127087738321005783207049440675514126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18377534249907522015431792292081571518899 : Int) * 345189629662137473694252771414317708666401 + (49916178583691865762994763471712027855765 : Int) * 127087738321005783207049440675514126562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082P03LogArgument.num = (345189629662137473694252771414317708666401 : Int) ∧ q11EdgeS004G018082P03LogArgument.den = (127087738321005783207049440675514126562500 : Nat) := N3.canonical hInt2 (-18377534249907522015431792292081571518899) (49916178583691865762994763471712027855765) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 345189629662137473694252771414317708666401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (345189629662137473694252771414317708666401 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 345189629662137473694252771414317708666401 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 127087738321005783207049440675514126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (127087738321005783207049440675514126562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 127087738321005783207049440675514126562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (127087738321005783207049440675514126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (254175476642011566414098881351028253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (345189629662137473694252771414317708666401 : Int) * 1 * (254175476642011566414098881351028253125000 : Int) = (345189629662137473694252771414317708666401 : Int) * 127087738321005783207049440675514126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082P03LogArgument / pow2z (1 : Int)) = N3.frac (345189629662137473694252771414317708666401) (254175476642011566414098881351028253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (254175476642011566414098881351028253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254175476642011566414098881351028253124999 rfl
  have hInt41 : (4 : Int) * 254175476642011566414098881351028253125000 < (345189629662137473694252771414317708666401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18866982418366155426362788838840113499202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G018082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G018082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 345189629662137473694252771414317708666401 : Int) - (Nat.log2 127087738321005783207049440675514126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G018082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G018082P03LogDown_exact : rdn (q11EdgeS004G018082P03LogArgument / pow2z q11EdgeS004G018082P03LogK) = q11EdgeS004G018082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P03LogArgument = N3.frac (345189629662137473694252771414317708666401) (127087738321005783207049440675514126562500) := rfl
  have hInt10 : (127087738321005783207049440675514126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (345189629662137473694252771414317708666401 : Int) * 1 * (508350953284023132828197762702056506250000 : Int) = (345189629662137473694252771414317708666401 : Int) * 127087738321005783207049440675514126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P03LogArgument / pow2z q11EdgeS004G018082P03LogK) = N3.frac (345189629662137473694252771414317708666401) (508350953284023132828197762702056506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (508350953284023132828197762702056506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746610209244 : Int) * 508350953284023132828197762702056506250000 ≤ (345189629662137473694252771414317708666401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 440006454059107719360638607793011894554176 rfl
  have hInt18 : (345189629662137473694252771414317708666401 : Int) * 1099511627776 < ((746610209244 : Int)+1) * 508350953284023132828197762702056506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68344499224915413467559154909044611695823 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082P03LogArgument / pow2z q11EdgeS004G018082P03LogK)) = N3.frac (746610209244) 1099511627776 := root129_rdn_cert (746610209244 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P03LogDown = N3.frac (186652552311) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746610209244 : Int) * 274877906944 = (186652552311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082P03LogArgument / pow2z q11EdgeS004G018082P03LogK)) = q11EdgeS004G018082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P03LogUp_exact : rup (q11EdgeS004G018082P03LogArgument / pow2z q11EdgeS004G018082P03LogK) = q11EdgeS004G018082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G018082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P03LogArgument = N3.frac (345189629662137473694252771414317708666401) (127087738321005783207049440675514126562500) := rfl
  have hInt10 : (127087738321005783207049440675514126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (508350953284023132828197762702056506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (345189629662137473694252771414317708666401 : Int) * 1 * (508350953284023132828197762702056506250000 : Int) = (345189629662137473694252771414317708666401 : Int) * 127087738321005783207049440675514126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P03LogArgument / pow2z q11EdgeS004G018082P03LogK) = N3.frac (345189629662137473694252771414317708666401) (508350953284023132828197762702056506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (508350953284023132828197762702056506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746610209245 : Int)-1) * 508350953284023132828197762702056506250000 < (345189629662137473694252771414317708666401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440006454059107719360638607793011894554175 rfl
  have hInt18 : (345189629662137473694252771414317708666401 : Int) * 1099511627776 ≤ (746610209245 : Int) * 508350953284023132828197762702056506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68344499224915413467559154909044611695824 rfl
  have hBridge19 : (rup (q11EdgeS004G018082P03LogArgument / pow2z q11EdgeS004G018082P03LogK)) = N3.frac (746610209245) 1099511627776 := root129_rup_cert (746610209245 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P03LogUp = N3.frac (746610209245) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746610209245 : Int) * 1099511627776 = (746610209245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082P03LogArgument / pow2z q11EdgeS004G018082P03LogK)) = q11EdgeS004G018082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P03LogY_exact : logCoordinate q11EdgeS004G018082P03LogDown = q11EdgeS004G018082P03LogY := by
  have hBridge1 : q11EdgeS004G018082P03LogDown = N3.frac (186652552311) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186652552311 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-88225354633 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082P03LogDown - (1 : Rat)) = N3.frac (-88225354633) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((186652552311 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (461530459255 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082P03LogDown + (1 : Rat)) = N3.frac (461530459255) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-88225354633 : Int) * 274877906944 * (461530459255 : Int) = (-88225354633 : Int) * 274877906944 * (461530459255 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082P03LogDown - (1 : Rat)) / (q11EdgeS004G018082P03LogDown + (1 : Rat))) = N3.frac (-88225354633) (461530459255) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082P03LogDown = ((q11EdgeS004G018082P03LogDown - (1 : Rat)) / (q11EdgeS004G018082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082P03LogDown = N3.frac (-88225354633) (461530459255) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt23 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-88225354633 : Int) * 461530459255 = (-88225354633 : Int) * 461530459255 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082P03LogDown = q11EdgeS004G018082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082P03LogH0 : Rat := ((307689393656608330989493424380746648893864198608606769988349689298072302382772528317582794029431009517063484190422993212 : Rat) / 303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125)
def q11EdgeS004G018082P03LogH1 : Rat := ((486277465781042664037315031888554097570296014924560182696778032141009446399449394844152069218183 : Rat) / 1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125)
def q11EdgeS004G018082P03LogH2 : Rat := ((1375557704183288693180259549360260801844759243782764440674172181359675872 : Rat) / 6697850400702957543701698482229823373848045094070188002867775516413953125)
def q11EdgeS004G018082P03LogH3 : Rat := ((4623451958911946511396772438219479455516324556623 : Rat) / 31443776955918138047879130246891530406704446183125)
def q11EdgeS004G018082P03LogH4 : Rat := ((2413167431822510897787476 : Rat) / 21088026117192990300347475)
def q11EdgeS004G018082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P03LogP1 : Rat := ((7783713200118614564689 : Rat) / 213010364820131215155025)
def q11EdgeS004G018082P03LogP2 : Rat := ((60586191181700763505778115804556360965666721 : Rat) / 45373415520805394008483593429857908234782750625)
def q11EdgeS004G018082P03LogP3 : Rat := ((471585536045914236043185362824950775734804886807125709786069014769 : Rat) / 9665007793222160957722508632366267494730223800967082255220455290640625)
def q11EdgeS004G018082P03LogP4 : Rat := ((3670686561905595358228972514092649068053658556436766987076171701538034974303336046891841 : Rat) / 2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625)
def q11EdgeS004G018082P03LogP5 : Rat := ((28571571445402596632355776224109847162723805901051834408794614333854629326809092042481289270243757811680802449 : Rat) / 438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625)
def q11EdgeS004G018082P03LogP6 : Rat := ((222392917807712275231020294021747113379873321573979863356439428424957570024608850184083485615840956918600426022625688421906340123361 : Rat) / 93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625)
theorem q11EdgeS004G018082P03LogH6_exact : hsum (q11EdgeS004G018082P03LogY ^ 2) 6 0 = q11EdgeS004G018082P03LogH6 := by
  have hBridge1 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt2 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge6 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge8 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082P03LogH5_exact : hsum (q11EdgeS004G018082P03LogY ^ 2) 5 1 = q11EdgeS004G018082P03LogH5 := by
  have hBridge1 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt2 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge6 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge8 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7783713200118614564689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 213010364820131215155025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH6)) = q11EdgeS004G018082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 5 0 q11EdgeS004G018082P03LogH6 q11EdgeS004G018082P03LogH5 q11EdgeS004G018082P03LogH6_exact hBridge32
theorem q11EdgeS004G018082P03LogH4_exact : hsum (q11EdgeS004G018082P03LogY ^ 2) 4 2 = q11EdgeS004G018082P03LogH4 := by
  have hBridge1 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt2 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge6 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge8 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P03LogH4 = N3.frac (2413167431822510897787476) (21088026117192990300347475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2343114013021443366705275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7783713200118614564689 : Int) * (1 : Int) * (2343114013021443366705275 : Int) = (7783713200118614564689 : Int) * 213010364820131215155025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH5) = N3.frac (7783713200118614564689) (2343114013021443366705275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2343114013021443366705275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21088026117192990300347475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2343114013021443366705275 + (7783713200118614564689 : Int) * 9) * (21088026117192990300347475 : Int) = (2413167431822510897787476 : Int) * 9 * 2343114013021443366705275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH5)) = N3.frac (2413167431822510897787476) (21088026117192990300347475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21088026117192990300347475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21088026117192990300347475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2413167431822510897787476 : Int) * 21088026117192990300347475 = (2413167431822510897787476 : Int) * 21088026117192990300347475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH5)) = q11EdgeS004G018082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 4 1 q11EdgeS004G018082P03LogH5 q11EdgeS004G018082P03LogH4 q11EdgeS004G018082P03LogH5_exact hBridge32
theorem q11EdgeS004G018082P03LogH3_exact : hsum (q11EdgeS004G018082P03LogY ^ 2) 3 3 = q11EdgeS004G018082P03LogH3 := by
  have hBridge1 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt2 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge6 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge8 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P03LogH3 = N3.frac (4623451958911946511396772438219479455516324556623) (31443776955918138047879130246891530406704446183125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P03LogH4 = N3.frac (2413167431822510897787476) (21088026117192990300347475) := rfl
  have hInt19 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21088026117192990300347475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4491968136559734006839875749555932915243492311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7783713200118614564689 : Int) * (2413167431822510897787476 : Int) * (4491968136559734006839875749555932915243492311875 : Int) = (18783403193173214936699526951935220038976034964 : Int) * 213010364820131215155025 * 21088026117192990300347475 := rfl
  have hBridge23 : ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH4) = N3.frac (18783403193173214936699526951935220038976034964) (4491968136559734006839875749555932915243492311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4491968136559734006839875749555932915243492311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31443776955918138047879130246891530406704446183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4491968136559734006839875749555932915243492311875 + (18783403193173214936699526951935220038976034964 : Int) * 7) * (31443776955918138047879130246891530406704446183125 : Int) = (4623451958911946511396772438219479455516324556623 : Int) * 7 * 4491968136559734006839875749555932915243492311875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH4)) = N3.frac (4623451958911946511396772438219479455516324556623) (31443776955918138047879130246891530406704446183125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31443776955918138047879130246891530406704446183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31443776955918138047879130246891530406704446183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4623451958911946511396772438219479455516324556623 : Int) * 31443776955918138047879130246891530406704446183125 = (4623451958911946511396772438219479455516324556623 : Int) * 31443776955918138047879130246891530406704446183125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH4)) = q11EdgeS004G018082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 3 2 q11EdgeS004G018082P03LogH4 q11EdgeS004G018082P03LogH3 q11EdgeS004G018082P03LogH4_exact hBridge32
theorem q11EdgeS004G018082P03LogH2_exact : hsum (q11EdgeS004G018082P03LogY ^ 2) 2 4 = q11EdgeS004G018082P03LogH2 := by
  have hBridge1 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt2 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge6 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge8 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P03LogH2 = N3.frac (1375557704183288693180259549360260801844759243782764440674172181359675872) (6697850400702957543701698482229823373848045094070188002867775516413953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P03LogH3 = N3.frac (4623451958911946511396772438219479455516324556623) (31443776955918138047879130246891530406704446183125) := rfl
  have hInt19 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31443776955918138047879130246891530406704446183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6697850400702957543701698482229823373848045094070188002867775516413953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7783713200118614564689 : Int) * (4623451958911946511396772438219479455516324556623 : Int) * (6697850400702957543701698482229823373848045094070188002867775516413953125 : Int) = (35987624042697184439919852914296127075150224968726840100617078076885247 : Int) * 213010364820131215155025 * 31443776955918138047879130246891530406704446183125 := rfl
  have hBridge23 : ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH3) = N3.frac (35987624042697184439919852914296127075150224968726840100617078076885247) (6697850400702957543701698482229823373848045094070188002867775516413953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6697850400702957543701698482229823373848045094070188002867775516413953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6697850400702957543701698482229823373848045094070188002867775516413953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6697850400702957543701698482229823373848045094070188002867775516413953125 + (35987624042697184439919852914296127075150224968726840100617078076885247 : Int) * 5) * (6697850400702957543701698482229823373848045094070188002867775516413953125 : Int) = (1375557704183288693180259549360260801844759243782764440674172181359675872 : Int) * 5 * 6697850400702957543701698482229823373848045094070188002867775516413953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH3)) = N3.frac (1375557704183288693180259549360260801844759243782764440674172181359675872) (6697850400702957543701698482229823373848045094070188002867775516413953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6697850400702957543701698482229823373848045094070188002867775516413953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6697850400702957543701698482229823373848045094070188002867775516413953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1375557704183288693180259549360260801844759243782764440674172181359675872 : Int) * 6697850400702957543701698482229823373848045094070188002867775516413953125 = (1375557704183288693180259549360260801844759243782764440674172181359675872 : Int) * 6697850400702957543701698482229823373848045094070188002867775516413953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH3)) = q11EdgeS004G018082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 2 3 q11EdgeS004G018082P03LogH3 q11EdgeS004G018082P03LogH2 q11EdgeS004G018082P03LogH3_exact hBridge32
theorem q11EdgeS004G018082P03LogH1_exact : hsum (q11EdgeS004G018082P03LogY ^ 2) 1 5 = q11EdgeS004G018082P03LogH1 := by
  have hBridge1 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt2 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge6 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge8 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P03LogH1 = N3.frac (486277465781042664037315031888554097570296014924560182696778032141009446399449394844152069218183) (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P03LogH2 = N3.frac (1375557704183288693180259549360260801844759243782764440674172181359675872) (6697850400702957543701698482229823373848045094070188002867775516413953125) := rfl
  have hInt19 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6697850400702957543701698482229823373848045094070188002867775516413953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7783713200118614564689 : Int) * (1375557704183288693180259549360260801844759243782764440674172181359675872 : Int) * (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 : Int) = (10706946659576320598804237256391505728217039520100247715223472340933698531585321913695416483808 : Int) * 213010364820131215155025 * 6697850400702957543701698482229823373848045094070188002867775516413953125 := rfl
  have hBridge23 : ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH2) = N3.frac (10706946659576320598804237256391505728217039520100247715223472340933698531585321913695416483808) (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 + (10706946659576320598804237256391505728217039520100247715223472340933698531585321913695416483808 : Int) * 3) * (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 : Int) = (486277465781042664037315031888554097570296014924560182696778032141009446399449394844152069218183 : Int) * 3 * 1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH2)) = N3.frac (486277465781042664037315031888554097570296014924560182696778032141009446399449394844152069218183) (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (486277465781042664037315031888554097570296014924560182696778032141009446399449394844152069218183 : Int) * 1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 = (486277465781042664037315031888554097570296014924560182696778032141009446399449394844152069218183 : Int) * 1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH2)) = q11EdgeS004G018082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 1 4 q11EdgeS004G018082P03LogH2 q11EdgeS004G018082P03LogH1 q11EdgeS004G018082P03LogH2_exact hBridge32
theorem q11EdgeS004G018082P03LogH0_exact : hsum (q11EdgeS004G018082P03LogY ^ 2) 0 6 = q11EdgeS004G018082P03LogH0 := by
  have hBridge1 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt2 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge6 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge8 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P03LogH0 = N3.frac (307689393656608330989493424380746648893864198608606769988349689298072302382772528317582794029431009517063484190422993212) (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P03LogH1 = N3.frac (486277465781042664037315031888554097570296014924560182696778032141009446399449394844152069218183) (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125) := rfl
  have hInt19 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7783713200118614564689 : Int) * (486277465781042664037315031888554097570296014924560182696778032141009446399449394844152069218183 : Int) * (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 : Int) = (3785044329320129683752102775252682455931818017120623992638470919491360125629350613530145972359608275803233373108540087 : Int) * 213010364820131215155025 * 1426711557364399030315532383896487775526236926213379804944663679400227243603592218791369958203125 := rfl
  have hBridge23 : ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH1) = N3.frac (3785044329320129683752102775252682455931818017120623992638470919491360125629350613530145972359608275803233373108540087) (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 + (3785044329320129683752102775252682455931818017120623992638470919491360125629350613530145972359608275803233373108540087 : Int) * 1) * (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 : Int) = (307689393656608330989493424380746648893864198608606769988349689298072302382772528317582794029431009517063484190422993212 : Int) * 1 * 303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH1)) = N3.frac (307689393656608330989493424380746648893864198608606769988349689298072302382772528317582794029431009517063484190422993212) (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307689393656608330989493424380746648893864198608606769988349689298072302382772528317582794029431009517063484190422993212 : Int) * 303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 = (307689393656608330989493424380746648893864198608606769988349689298072302382772528317582794029431009517063484190422993212 : Int) * 303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P03LogY ^ 2) * q11EdgeS004G018082P03LogH1)) = q11EdgeS004G018082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 0 5 q11EdgeS004G018082P03LogH1 q11EdgeS004G018082P03LogH0 q11EdgeS004G018082P03LogH1_exact hBridge32
theorem q11EdgeS004G018082P03LogP0_exact : (q11EdgeS004G018082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P03LogP0 := by
  have hBridge1 : q11EdgeS004G018082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082P03LogP1_exact : (q11EdgeS004G018082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P03LogP1 := by
  have hBridge1 : q11EdgeS004G018082P03LogP1 = N3.frac (7783713200118614564689) (213010364820131215155025) := rfl
  have hBridge2 : q11EdgeS004G018082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt4 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge8 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge10 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7783713200118614564689 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 1 * 213010364820131215155025 := rfl
  have hBridge15 : (q11EdgeS004G018082P03LogP0 * (q11EdgeS004G018082P03LogY ^ 2)) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7783713200118614564689 : Int) * 213010364820131215155025 = (7783713200118614564689 : Int) * 213010364820131215155025 := rfl
  have hBridge19 : (q11EdgeS004G018082P03LogP0 * (q11EdgeS004G018082P03LogY ^ 2)) = q11EdgeS004G018082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 0 q11EdgeS004G018082P03LogP0 q11EdgeS004G018082P03LogP1 q11EdgeS004G018082P03LogP0_exact hBridge19
theorem q11EdgeS004G018082P03LogP2_exact : (q11EdgeS004G018082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P03LogP2 := by
  have hBridge1 : q11EdgeS004G018082P03LogP2 = N3.frac (60586191181700763505778115804556360965666721) (45373415520805394008483593429857908234782750625) := rfl
  have hBridge2 : q11EdgeS004G018082P03LogP1 = N3.frac (7783713200118614564689) (213010364820131215155025) := rfl
  have hBridge3 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt4 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge8 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge10 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge9.trans hBridge8
  have hInt11 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45373415520805394008483593429857908234782750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7783713200118614564689 : Int) * (7783713200118614564689 : Int) * (45373415520805394008483593429857908234782750625 : Int) = (60586191181700763505778115804556360965666721 : Int) * 213010364820131215155025 * 213010364820131215155025 := rfl
  have hBridge15 : (q11EdgeS004G018082P03LogP1 * (q11EdgeS004G018082P03LogY ^ 2)) = N3.frac (60586191181700763505778115804556360965666721) (45373415520805394008483593429857908234782750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45373415520805394008483593429857908234782750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45373415520805394008483593429857908234782750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60586191181700763505778115804556360965666721 : Int) * 45373415520805394008483593429857908234782750625 = (60586191181700763505778115804556360965666721 : Int) * 45373415520805394008483593429857908234782750625 := rfl
  have hBridge19 : (q11EdgeS004G018082P03LogP1 * (q11EdgeS004G018082P03LogY ^ 2)) = q11EdgeS004G018082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 1 q11EdgeS004G018082P03LogP1 q11EdgeS004G018082P03LogP2 q11EdgeS004G018082P03LogP1_exact hBridge19
theorem q11EdgeS004G018082P03LogP3_exact : (q11EdgeS004G018082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P03LogP3 := by
  have hBridge1 : q11EdgeS004G018082P03LogP3 = N3.frac (471585536045914236043185362824950775734804886807125709786069014769) (9665007793222160957722508632366267494730223800967082255220455290640625) := rfl
  have hBridge2 : q11EdgeS004G018082P03LogP2 = N3.frac (60586191181700763505778115804556360965666721) (45373415520805394008483593429857908234782750625) := rfl
  have hBridge3 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt4 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge8 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge10 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge9.trans hBridge8
  have hInt11 : (45373415520805394008483593429857908234782750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9665007793222160957722508632366267494730223800967082255220455290640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60586191181700763505778115804556360965666721 : Int) * (7783713200118614564689 : Int) * (9665007793222160957722508632366267494730223800967082255220455290640625 : Int) = (471585536045914236043185362824950775734804886807125709786069014769 : Int) * 45373415520805394008483593429857908234782750625 * 213010364820131215155025 := rfl
  have hBridge15 : (q11EdgeS004G018082P03LogP2 * (q11EdgeS004G018082P03LogY ^ 2)) = N3.frac (471585536045914236043185362824950775734804886807125709786069014769) (9665007793222160957722508632366267494730223800967082255220455290640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9665007793222160957722508632366267494730223800967082255220455290640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9665007793222160957722508632366267494730223800967082255220455290640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (471585536045914236043185362824950775734804886807125709786069014769 : Int) * 9665007793222160957722508632366267494730223800967082255220455290640625 = (471585536045914236043185362824950775734804886807125709786069014769 : Int) * 9665007793222160957722508632366267494730223800967082255220455290640625 := rfl
  have hBridge19 : (q11EdgeS004G018082P03LogP2 * (q11EdgeS004G018082P03LogY ^ 2)) = q11EdgeS004G018082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 2 q11EdgeS004G018082P03LogP2 q11EdgeS004G018082P03LogP3 q11EdgeS004G018082P03LogP2_exact hBridge19
theorem q11EdgeS004G018082P03LogP4_exact : (q11EdgeS004G018082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P03LogP4 := by
  have hBridge1 : q11EdgeS004G018082P03LogP4 = N3.frac (3670686561905595358228972514092649068053658556436766987076171701538034974303336046891841) (2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625) := rfl
  have hBridge2 : q11EdgeS004G018082P03LogP3 = N3.frac (471585536045914236043185362824950775734804886807125709786069014769) (9665007793222160957722508632366267494730223800967082255220455290640625) := rfl
  have hBridge3 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt4 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge8 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge10 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge9.trans hBridge8
  have hInt11 : (9665007793222160957722508632366267494730223800967082255220455290640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (471585536045914236043185362824950775734804886807125709786069014769 : Int) * (7783713200118614564689 : Int) * (2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625 : Int) = (3670686561905595358228972514092649068053658556436766987076171701538034974303336046891841 : Int) * 9665007793222160957722508632366267494730223800967082255220455290640625 * 213010364820131215155025 := rfl
  have hBridge15 : (q11EdgeS004G018082P03LogP3 * (q11EdgeS004G018082P03LogY ^ 2)) = N3.frac (3670686561905595358228972514092649068053658556436766987076171701538034974303336046891841) (2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3670686561905595358228972514092649068053658556436766987076171701538034974303336046891841 : Int) * 2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625 = (3670686561905595358228972514092649068053658556436766987076171701538034974303336046891841 : Int) * 2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625 := rfl
  have hBridge19 : (q11EdgeS004G018082P03LogP3 * (q11EdgeS004G018082P03LogY ^ 2)) = q11EdgeS004G018082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 3 q11EdgeS004G018082P03LogP3 q11EdgeS004G018082P03LogP4 q11EdgeS004G018082P03LogP3_exact hBridge19
theorem q11EdgeS004G018082P03LogP5_exact : (q11EdgeS004G018082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P03LogP5 := by
  have hBridge1 : q11EdgeS004G018082P03LogP5 = N3.frac (28571571445402596632355776224109847162723805901051834408794614333854629326809092042481289270243757811680802449) (438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625) := rfl
  have hBridge2 : q11EdgeS004G018082P03LogP4 = N3.frac (3670686561905595358228972514092649068053658556436766987076171701538034974303336046891841) (2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625) := rfl
  have hBridge3 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt4 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge8 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge10 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge9.trans hBridge8
  have hInt11 : (2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3670686561905595358228972514092649068053658556436766987076171701538034974303336046891841 : Int) * (7783713200118614564689 : Int) * (438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625 : Int) = (28571571445402596632355776224109847162723805901051834408794614333854629326809092042481289270243757811680802449 : Int) * 2058746836023663824409137639100270960355320239846146904682054371428899341419324991040937890625 * 213010364820131215155025 := rfl
  have hBridge15 : (q11EdgeS004G018082P03LogP4 * (q11EdgeS004G018082P03LogY ^ 2)) = N3.frac (28571571445402596632355776224109847162723805901051834408794614333854629326809092042481289270243757811680802449) (438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28571571445402596632355776224109847162723805901051834408794614333854629326809092042481289270243757811680802449 : Int) * 438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625 = (28571571445402596632355776224109847162723805901051834408794614333854629326809092042481289270243757811680802449 : Int) * 438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625 := rfl
  have hBridge19 : (q11EdgeS004G018082P03LogP4 * (q11EdgeS004G018082P03LogY ^ 2)) = q11EdgeS004G018082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 4 q11EdgeS004G018082P03LogP4 q11EdgeS004G018082P03LogP5 q11EdgeS004G018082P03LogP4_exact hBridge19
theorem q11EdgeS004G018082P03LogP6_exact : (q11EdgeS004G018082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P03LogP6 := by
  have hBridge1 : q11EdgeS004G018082P03LogP6 = N3.frac (222392917807712275231020294021747113379873321573979863356439428424957570024608850184083485615840956918600426022625688421906340123361) (93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625) := rfl
  have hBridge2 : q11EdgeS004G018082P03LogP5 = N3.frac (28571571445402596632355776224109847162723805901051834408794614333854629326809092042481289270243757811680802449) (438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625) := rfl
  have hBridge3 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hInt4 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge8 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge10 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge9.trans hBridge8
  have hInt11 : (438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28571571445402596632355776224109847162723805901051834408794614333854629326809092042481289270243757811680802449 : Int) * (7783713200118614564689 : Int) * (93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625 : Int) = (222392917807712275231020294021747113379873321573979863356439428424957570024608850184083485615840956918600426022625688421906340123361 : Int) * 438534414613691488175672902749630543200479625673140181811993100113392413069470674897622868769222801213939755869140625 * 213010364820131215155025 := rfl
  have hBridge15 : (q11EdgeS004G018082P03LogP5 * (q11EdgeS004G018082P03LogY ^ 2)) = N3.frac (222392917807712275231020294021747113379873321573979863356439428424957570024608850184083485615840956918600426022625688421906340123361) (93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222392917807712275231020294021747113379873321573979863356439428424957570024608850184083485615840956918600426022625688421906340123361 : Int) * 93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625 = (222392917807712275231020294021747113379873321573979863356439428424957570024608850184083485615840956918600426022625688421906340123361 : Int) * 93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625 := rfl
  have hBridge19 : (q11EdgeS004G018082P03LogP5 * (q11EdgeS004G018082P03LogY ^ 2)) = q11EdgeS004G018082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03LogY ^ 2) 5 q11EdgeS004G018082P03LogP5 q11EdgeS004G018082P03LogP6 q11EdgeS004G018082P03LogP5_exact hBridge19
def q11EdgeS004G018082P03LogPositive : QI := ⟨((1098649847603 : Rat) / 1099511627776), ((1098649849683 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P03LogPositive_exact : logPos q11EdgeS004G018082P03LogArgument q11EdgeS004G018082P03LogK = q11EdgeS004G018082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082P03LogArgument q11EdgeS004G018082P03LogK q11EdgeS004G018082P03LogDown q11EdgeS004G018082P03LogUp q11EdgeS004G018082P03LogY q11EdgeS004G018082P03LogH0 q11EdgeS004G018082P03LogP6 q11EdgeS004G018082P03LogPositive
    q11EdgeS004G018082P03LogDown_exact q11EdgeS004G018082P03LogUp_exact q11EdgeS004G018082P03LogY_exact q11EdgeS004G018082P03LogH0_exact q11EdgeS004G018082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P03LogDown = N3.frac (186652552311) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G018082P03LogUp = N3.frac (746610209245) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082P03LogY = N3.frac (-88225354633) (461530459255) := rfl
  have hBridge7 : q11EdgeS004G018082P03LogH0 = N3.frac (307689393656608330989493424380746648893864198608606769988349689298072302382772528317582794029431009517063484190422993212) (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125) := rfl
  have hBridge8 : q11EdgeS004G018082P03LogP6 = N3.frac (222392917807712275231020294021747113379873321573979863356439428424957570024608850184083485615840956918600426022625688421906340123361) (93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (186652552311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186652552310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (461530459255 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461530459254 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-88225354633 : Int) * 1 < (0 : Int) * 461530459255 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88225354632 rfl
  have hBridge16 : q11EdgeS004G018082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082P03LogY) = N3.frac (88225354633) (461530459255) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-88225354633) (461530459255))
  have hInt18 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-88225354633 : Int) * (307689393656608330989493424380746648893864198608606769988349689298072302382772528317582794029431009517063484190422993212 : Int) * (140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875 : Int) = (-27146005872167010625530301163012941515987506099986677448266812616737793720994917220588776852585545853850123957474657478406051751196 : Int) * 461530459255 * 303904349327288201305741321605493966437932380591486145995711218378580942257143177704052648057071401241260250817314453125 := rfl
  have hBridge22 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0) = N3.frac (-27146005872167010625530301163012941515987506099986677448266812616737793720994917220588776852585545853850123957474657478406051751196) (140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-27146005872167010625530301163012941515987506099986677448266812616737793720994917220588776852585545853850123957474657478406051751196 : Int) * (140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875 : Int) = (-54292011744334021251060602326025883031975012199973354896533625233475587441989834441177553705171091707700247914949314956812103502392 : Int) * 1 * 140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0)) = N3.frac (-54292011744334021251060602326025883031975012199973354896533625233475587441989834441177553705171091707700247914949314956812103502392) (140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43112656630635183545521377363669600851356051503765831418078914793139430981040239181645399555998379702720603688893963459219202468734669581480775146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88225354633 : Int) * (222392917807712275231020294021747113379873321573979863356439428424957570024608850184083485615840956918600426022625688421906340123361 : Int) * (43112656630635183545521377363669600851356051503765831418078914793139430981040239181645399555998379702720603688893963459219202468734669581480775146484375 : Int) = (19620694041453036384684067442488568892183383040480023189822750256975702243399046344601132850536322826669597499871033042838448983294641192881513 : Int) * 461530459255 * 93412375643045105624426134417795677001716919984100154096510833965411518635783693594793832858008516235173185067997432574390192440722900390625 := rfl
  have hBridge32 : ((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) = N3.frac (19620694041453036384684067442488568892183383040480023189822750256975702243399046344601132850536322826669597499871033042838448983294641192881513) (43112656630635183545521377363669600851356051503765831418078914793139430981040239181645399555998379702720603688893963459219202468734669581480775146484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (461530459255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-88225354633 : Int) * (-88225354633 : Int) * (213010364820131215155025 : Int) = (7783713200118614564689 : Int) * 461530459255 * 461530459255 := rfl
  have hBridge37 : (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) = N3.frac (7783713200118614564689) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082P03LogY ^ 2) = (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogY) := pow_two q11EdgeS004G018082P03LogY
  have hBridge39 : (q11EdgeS004G018082P03LogY ^ 2) = N3.frac (7783713200118614564689) (213010364820131215155025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 213010364820131215155025 - (7783713200118614564689 : Int) * 1) * (213010364820131215155025 : Int) = (205226651620012600590336 : Int) * 1 * 213010364820131215155025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2)) = N3.frac (205226651620012600590336) (213010364820131215155025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (43112656630635183545521377363669600851356051503765831418078914793139430981040239181645399555998379702720603688893963459219202468734669581480775146484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (213010364820131215155025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (41537256509653175477734689791525638568372921531697420830566378297593812772258394670913093258067027926865672244472227359532628223022536536883200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (205226651620012600590336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19620694041453036384684067442488568892183383040480023189822750256975702243399046344601132850536322826669597499871033042838448983294641192881513 : Int) * 213010364820131215155025 * (41537256509653175477734689791525638568372921531697420830566378297593812772258394670913093258067027926865672244472227359532628223022536536883200000000000 : Int) = (19620694041453036384684067442488568892183383040480023189822750256975702243399046344601132850536322826669597499871033042838448983294641192881513 : Int) * 43112656630635183545521377363669600851356051503765831418078914793139430981040239181645399555998379702720603688893963459219202468734669581480775146484375 * (205226651620012600590336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2))) = N3.frac (19620694041453036384684067442488568892183383040480023189822750256975702243399046344601132850536322826669597499871033042838448983294641192881513) (41537256509653175477734689791525638568372921531697420830566378297593812772258394670913093258067027926865672244472227359532628223022536536883200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (41537256509653175477734689791525638568372921531697420830566378297593812772258394670913093258067027926865672244472227359532628223022536536883200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (20768628254826587738867344895762819284186460765848710415283189148796906386129197335456546629033513963432836122236113679766314111511268268441600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19620694041453036384684067442488568892183383040480023189822750256975702243399046344601132850536322826669597499871033042838448983294641192881513 : Int) * (20768628254826587738867344895762819284186460765848710415283189148796906386129197335456546629033513963432836122236113679766314111511268268441600000000000 : Int) = (19620694041453036384684067442488568892183383040480023189822750256975702243399046344601132850536322826669597499871033042838448983294641192881513 : Int) * 1 * 41537256509653175477734689791525638568372921531697420830566378297593812772258394670913093258067027926865672244472227359532628223022536536883200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2)))) = N3.frac (19620694041453036384684067442488568892183383040480023189822750256975702243399046344601132850536322826669597499871033042838448983294641192881513) (20768628254826587738867344895762819284186460765848710415283189148796906386129197335456546629033513963432836122236113679766314111511268268441600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G018082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G018082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((746610209245 : Int) * 274877906944 - (186652552311 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G018082P03LogUp - q11EdgeS004G018082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746610209244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (186652552311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (746610209244 : Int) = (1 : Int) * 1099511627776 * (186652552311 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082P03LogUp - q11EdgeS004G018082P03LogDown) / q11EdgeS004G018082P03LogDown) = N3.frac (1) (746610209244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20768628254826587738867344895762819284186460765848710415283189148796906386129197335456546629033513963432836122236113679766314111511268268441600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (319836875124329451178557111394747416976471495794070140395361112891472358346389638966030818087116115036865676282436150668401237317273531334000640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-54292011744334021251060602326025883031975012199973354896533625233475587441989834441177553705171091707700247914949314956812103502392 : Int) * 20768628254826587738867344895762819284186460765848710415283189148796906386129197335456546629033513963432836122236113679766314111511268268441600000000000 - (19620694041453036384684067442488568892183383040480023189822750256975702243399046344601132850536322826669597499871033042838448983294641192881513 : Int) * 140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875) * (319836875124329451178557111394747416976471495794070140395361112891472358346389638966030818087116115036865676282436150668401237317273531334000640000000000 : Int) = (-123801864524426141567305631911263612936117569941537432705072889542840379575315933333587943227784752256425450976048835587791629146076108204113030730242897 : Int) * 140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875 * 20768628254826587738867344895762819284186460765848710415283189148796906386129197335456546629033513963432836122236113679766314111511268268441600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2))))) = N3.frac (-123801864524426141567305631911263612936117569941537432705072889542840379575315933333587943227784752256425450976048835587791629146076108204113030730242897) (319836875124329451178557111394747416976471495794070140395361112891472358346389638966030818087116115036865676282436150668401237317273531334000640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (319836875124329451178557111394747416976471495794070140395361112891472358346389638966030818087116115036865676282436150668401237317273531334000640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15617034918180148983327983954821651219554272255569831073992241840403923747382306590138223539409966554534456849728327669355529165882496647168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-123801864524426141567305631911263612936117569941537432705072889542840379575315933333587943227784752256425450976048835587791629146076108204113030730242897 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 319836875124329451178557111394747416976471495794070140395361112891472358346389638966030818087116115036865676282436150668401237317273531334000640000000000) * (15617034918180148983327983954821651219554272255569831073992241840403923747382306590138223539409966554534456849728327669355529165882496647168000000000000000000000 : Int) = (15604794528253827704704176480606073191113685304367647705664415487152991261480120312373071737496308567216229214986699320292703793994650549323636803780760218483987 : Int) * 319836875124329451178557111394747416976471495794070140395361112891472358346389638966030818087116115036865676282436150668401237317273531334000640000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2))))) + ((q11EdgeS004G018082P03LogK : Rat) * L2.lo)) = N3.frac (15604794528253827704704176480606073191113685304367647705664415487152991261480120312373071737496308567216229214986699320292703793994650549323636803780760218483987) (15617034918180148983327983954821651219554272255569831073992241840403923747382306590138223539409966554534456849728327669355529165882496647168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (20768628254826587738867344895762819284186460765848710415283189148796906386129197335456546629033513963432836122236113679766314111511268268441600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1599184375621647255892785556973737084882357478970350701976805564457361791731948194830154090435580575184328381412180753342006186586367656670003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-54292011744334021251060602326025883031975012199973354896533625233475587441989834441177553705171091707700247914949314956812103502392 : Int) * 20768628254826587738867344895762819284186460765848710415283189148796906386129197335456546629033513963432836122236113679766314111511268268441600000000000 + (19620694041453036384684067442488568892183383040480023189822750256975702243399046344601132850536322826669597499871033042838448983294641192881513 : Int) * 140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875) * (1599184375621647255892785556973737084882357478970350701976805564457361791731948194830154090435580575184328381412180753342006186586367656670003200000000000 : Int) = (-619009319600543825452760556314971678537348240311446175291440876481498358302321521184486579070349302299533539573126162958819057133259397593190409947461483 : Int) * 140261113914615273852381682828814284261230488067024049504370577878622058735129927110041495132479047265205220614691628656530419921875 * 20768628254826587738867344895762819284186460765848710415283189148796906386129197335456546629033513963432836122236113679766314111511268268441600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2))))) = N3.frac (-619009319600543825452760556314971678537348240311446175291440876481498358302321521184486579070349302299533539573126162958819057133259397593190409947461483) (1599184375621647255892785556973737084882357478970350701976805564457361791731948194830154090435580575184328381412180753342006186586367656670003200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1599184375621647255892785556973737084882357478970350701976805564457361791731948194830154090435580575184328381412180753342006186586367656670003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746610209244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (533061458540549085297595185657912361627452492990116900658935188152453930577316064943384696811860191728109460470726917780668728862122552223334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-619009319600543825452760556314971678537348240311446175291440876481498358302321521184486579070349302299533539573126162958819057133259397593190409947461483 : Int) * 746610209244 + (1 : Int) * 1599184375621647255892785556973737084882357478970350701976805564457361791731948194830154090435580575184328381412180753342006186586367656670003200000000000) * (533061458540549085297595185657912361627452492990116900658935188152453930577316064943384696811860191728109460470726917780668728862122552223334400000000000 : Int) = (-206336439866133966235763085423369151204942210927685456988150234028746259711377333372829956978118221341566657552038445832176941341065992299485869982487161 : Int) * 1599184375621647255892785556973737084882357478970350701976805564457361791731948194830154090435580575184328381412180753342006186586367656670003200000000000 * 746610209244 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2))))) + ((q11EdgeS004G018082P03LogUp - q11EdgeS004G018082P03LogDown) / q11EdgeS004G018082P03LogDown)) = N3.frac (-206336439866133966235763085423369151204942210927685456988150234028746259711377333372829956978118221341566657552038445832176941341065992299485869982487161) (533061458540549085297595185657912361627452492990116900658935188152453930577316064943384696811860191728109460470726917780668728862122552223334400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (533061458540549085297595185657912361627452492990116900658935188152453930577316064943384696811860191728109460470726917780668728862122552223334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5205678306060049661109327984940550406518090751856610357997413946801307915794102196712741179803322184844818949909442556451843055294165549056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-206336439866133966235763085423369151204942210927685456988150234028746259711377333372829956978118221341566657552038445832176941341065992299485869982487161 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 533061458540549085297595185657912361627452492990116900658935188152453930577316064943384696811860191728109460470726917780668728862122552223334400000000000) * (5205678306060049661109327984940550406518090751856610357997413946801307915794102196712741179803322184844818949909442556451843055294165549056000000000000000000000 : Int) = (5201598185927476452129378071782277995923138552102296197235399109604069418365773429900283576522314423600356321678509153615784007080270644139101447864829373978191 : Int) * 533061458540549085297595185657912361627452492990116900658935188152453930577316064943384696811860191728109460470726917780668728862122552223334400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2))))) + ((q11EdgeS004G018082P03LogUp - q11EdgeS004G018082P03LogDown) / q11EdgeS004G018082P03LogDown)) + ((q11EdgeS004G018082P03LogK : Rat) * L2.hi)) = N3.frac (5201598185927476452129378071782277995923138552102296197235399109604069418365773429900283576522314423600356321678509153615784007080270644139101447864829373978191) (5205678306060049661109327984940550406518090751856610357997413946801307915794102196712741179803322184844818949909442556451843055294165549056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15617034918180148983327983954821651219554272255569831073992241840403923747382306590138223539409966554534456849728327669355529165882496647168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1098649847603 : Int) * 15617034918180148983327983954821651219554272255569831073992241840403923747382306590138223539409966554534456849728327669355529165882496647168000000000000000000000 ≤ (15604794528253827704704176480606073191113685304367647705664415487152991261480120312373071737496308567216229214986699320292703793994650549323636803780760218483987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1033867868809975006722079984682560106116353841162893115078364832706926287655825205879787852482486568345757955003245989042550506842816418901578856073949360422912 rfl
  have hInt115 : (15604794528253827704704176480606073191113685304367647705664415487152991261480120312373071737496308567216229214986699320292703793994650549323636803780760218483987 : Int) * 1099511627776 < ((1098649847603 : Int)+1) * 15617034918180148983327983954821651219554272255569831073992241840403923747382306590138223539409966554534456849728327669355529165882496647168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583167049370173976605903970139091113437918414406937958913877007696997459726481384258435686927479986188698894725081680312978659039680228266421143926050639577087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2))))) + ((q11EdgeS004G018082P03LogK : Rat) * L2.lo))) = N3.frac (1098649847603) 1099511627776 := root129_rdn_cert (1098649847603 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5205678306060049661109327984940550406518090751856610357997413946801307915794102196712741179803322184844818949909442556451843055294165549056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1098649849683 : Int)-1) * 5205678306060049661109327984940550406518090751856610357997413946801307915794102196712741179803322184844818949909442556451843055294165549056000000000000000000000 < (5201598185927476452129378071782277995923138552102296197235399109604069418365773429900283576522314423600356321678509153615784007080270644139101447864829373978191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86380321463593032880988939352763663876146457685386851804114652866001594272332860957736375734811927835323890775537740465690270014070111664944603259843133833215 rfl
  have hInt119 : (5201598185927476452129378071782277995923138552102296197235399109604069418365773429900283576522314423600356321678509153615784007080270644139101447864829373978191 : Int) * 1099511627776 ≤ (1098649849683 : Int) * 5205678306060049661109327984940550406518090751856610357997413946801307915794102196712741179803322184844818949909442556451843055294165549056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5119297984596456628228339045587786742641944294171223506193299293935306321521769335755004804068510257009495059133904815986152785280095437391055396740156866166784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2))))) + ((q11EdgeS004G018082P03LogUp - q11EdgeS004G018082P03LogDown) / q11EdgeS004G018082P03LogDown)) + ((q11EdgeS004G018082P03LogK : Rat) * L2.hi))) = N3.frac (1098649849683) 1099511627776 := root129_rup_cert (1098649849683 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082P03LogPositive.lo = N3.frac (1098649847603) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G018082P03LogPositive.hi = N3.frac (1098649849683) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1098649847603 : Int) * 1099511627776 = (1098649847603 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2))))) + ((q11EdgeS004G018082P03LogK : Rat) * L2.lo))) = q11EdgeS004G018082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1098649849683 : Int) * 1099511627776 = (1098649849683 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082P03LogY * q11EdgeS004G018082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P03LogY) * q11EdgeS004G018082P03LogP6) / ((1 : Rat) - (q11EdgeS004G018082P03LogY ^ 2))))) + ((q11EdgeS004G018082P03LogUp - q11EdgeS004G018082P03LogDown) / q11EdgeS004G018082P03LogDown)) + ((q11EdgeS004G018082P03LogK : Rat) * L2.hi))) = q11EdgeS004G018082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082P03LogValue : QI := ⟨((1098649847603 : Rat) / 1099511627776), ((1098649849683 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G018082P03LogValue_exact : logI q11EdgeS004G018082P03LogArgument = q11EdgeS004G018082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082P03LogArgument q11EdgeS004G018082P03LogK q11EdgeS004G018082P03LogPositive q11EdgeS004G018082P03LogValue q11EdgeS004G018082P03LogK_exact q11EdgeS004G018082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P03LogArgument = N3.frac (345189629662137473694252771414317708666401) (127087738321005783207049440675514126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (127087738321005783207049440675514126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127087738321005783207049440675514126562499 rfl
  have hInt7 : (0 : Int) * 127087738321005783207049440675514126562500 < (345189629662137473694252771414317708666401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345189629662137473694252771414317708666400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P03LogPositive.lo = N3.frac (1098649847603) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G018082P03LogPositive.hi = N3.frac (1098649849683) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G018082P03LogValue.lo = N3.frac (1098649847603) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G018082P03LogValue.hi = N3.frac (1098649849683) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1098649847603 : Int) * 1099511627776 = (1098649847603 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G018082P03LogPositive.lo = q11EdgeS004G018082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1098649849683 : Int) * 1099511627776 = (1098649849683 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G018082P03LogPositive.hi = q11EdgeS004G018082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082P03AtanMagnitude : Rat := ((522583605307988931951 : Rat) / 268506992693750000000)
def q11EdgeS004G018082P03AtanReduced : Rat := ((268506992693750000000 : Rat) / 522583605307988931951)
def q11EdgeS004G018082P03AtanRatio : Rat := ((14430380079511068049 : Rat) / 1313674203309727863902)
def q11EdgeS004G018082P03AtanDown : Rat := ((12077858155 : Rat) / 1099511627776)
def q11EdgeS004G018082P03AtanUp : Rat := ((3019464539 : Rat) / 274877906944)
def q11EdgeS004G018082P03AtanIndex : Nat := 2
theorem q11EdgeS004G018082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082P03AtanArgument = q11EdgeS004G018082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082P03AtanArgument = N3.frac (522583605307988931951) (268506992693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (268506992693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268506992693749999999 rfl
  have hInt5 : (0 : Int) * 268506992693750000000 ≤ (522583605307988931951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 522583605307988931951 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082P03AtanMagnitude = N3.frac (522583605307988931951) (268506992693750000000) := rfl
  have hInt8 : (268506992693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (268506992693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (522583605307988931951 : Int) * 268506992693750000000 = (522583605307988931951 : Int) * 268506992693750000000 := rfl
  have hBridge11 : q11EdgeS004G018082P03AtanArgument = q11EdgeS004G018082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082P03AtanMagnitude = q11EdgeS004G018082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G018082P03AtanMagnitude = N3.frac (522583605307988931951) (268506992693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (268506992693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268506992693749999999 rfl
  have hInt5 : (1 : Int) * 268506992693750000000 < (522583605307988931951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254076612614238931950 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (268506992693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (522583605307988931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (522583605307988931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 268506992693750000000 * (522583605307988931951 : Int) = (268506992693750000000 : Int) * 1 * (522583605307988931951 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082P03AtanMagnitude) = N3.frac (268506992693750000000) (522583605307988931951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082P03AtanReduced = N3.frac (268506992693750000000) (522583605307988931951) := rfl
  have hInt14 : (522583605307988931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (522583605307988931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (268506992693750000000 : Int) * 522583605307988931951 = (268506992693750000000 : Int) * 522583605307988931951 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082P03AtanMagnitude) = q11EdgeS004G018082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082P03AtanIndex_exact : atIdx q11EdgeS004G018082P03AtanReduced = q11EdgeS004G018082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G018082P03AtanReduced = N3.frac (268506992693750000000) (522583605307988931951) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (522583605307988931951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522583605307988931950 rfl
  have hInt12 : (1 : Int) * 522583605307988931951 ≤ (268506992693750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1625472336242011068049 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (522583605307988931951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522583605307988931950 rfl
  have hInt24 : (3 : Int) * 522583605307988931951 ≤ (268506992693750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580305125626033204147 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (522583605307988931951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522583605307988931950 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (268506992693750000000 : Int) * 8 < (5 : Int) * 522583605307988931951 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464862084989944659754 rfl
  have hBridge37 : q11EdgeS004G018082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G018082P03AtanIndex]
theorem q11EdgeS004G018082P03AtanRatio_exact : (q11EdgeS004G018082P03AtanReduced - (q11EdgeS004G018082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082P03AtanReduced * ((q11EdgeS004G018082P03AtanIndex : Rat) / 4)) = q11EdgeS004G018082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G018082P03AtanReduced = N3.frac (268506992693750000000) (522583605307988931951) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G018082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G018082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G018082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (522583605307988931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1045167210615977863902 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((268506992693750000000 : Int) * 2 - (1 : Int) * 522583605307988931951) * (1045167210615977863902 : Int) = (14430380079511068049 : Int) * 522583605307988931951 * 2 := rfl
  have hBridge16 : (q11EdgeS004G018082P03AtanReduced - ((q11EdgeS004G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (14430380079511068049) (1045167210615977863902) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (522583605307988931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522583605307988931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268506992693750000000 : Int) * (1 : Int) * (522583605307988931951 : Int) = (134253496346875000000 : Int) * 522583605307988931951 * 2 := rfl
  have hBridge22 : (q11EdgeS004G018082P03AtanReduced * ((q11EdgeS004G018082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (134253496346875000000) (522583605307988931951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (522583605307988931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (522583605307988931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 522583605307988931951 + (134253496346875000000 : Int) * 1) * (522583605307988931951 : Int) = (656837101654863931951 : Int) * 1 * 522583605307988931951 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082P03AtanReduced * ((q11EdgeS004G018082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (656837101654863931951) (522583605307988931951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1045167210615977863902 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (522583605307988931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1313674203309727863902 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (656837101654863931951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14430380079511068049 : Int) * 522583605307988931951 * (1313674203309727863902 : Int) = (14430380079511068049 : Int) * 1045167210615977863902 * (656837101654863931951 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P03AtanReduced - ((q11EdgeS004G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P03AtanReduced * ((q11EdgeS004G018082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14430380079511068049) (1313674203309727863902) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082P03AtanRatio = N3.frac (14430380079511068049) (1313674203309727863902) := rfl
  have hInt35 : (1313674203309727863902 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1313674203309727863902 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14430380079511068049 : Int) * 1313674203309727863902 = (14430380079511068049 : Int) * 1313674203309727863902 := rfl
  have hBridge38 : ((q11EdgeS004G018082P03AtanReduced - ((q11EdgeS004G018082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P03AtanReduced * ((q11EdgeS004G018082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082P03AtanDown_exact : rdn q11EdgeS004G018082P03AtanRatio = q11EdgeS004G018082P03AtanDown := by
  have hBridge1 : q11EdgeS004G018082P03AtanRatio = N3.frac (14430380079511068049) (1313674203309727863902) := rfl
  have hInt2 : 0 < (1313674203309727863902 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12077858155 : Int) * 1313674203309727863902 ≤ (14430380079511068049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1192054064904793708214 rfl
  have hInt4 : (14430380079511068049 : Int) * 1099511627776 < ((12077858155 : Int)+1) * 1313674203309727863902 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121620138404934155687 rfl
  have hBridge5 : (rdn q11EdgeS004G018082P03AtanRatio) = N3.frac (12077858155) 1099511627776 := root129_rdn_cert (12077858155 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12077858155 : Int) * 1099511627776 = (12077858155 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082P03AtanRatio) = q11EdgeS004G018082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082P03AtanUp_exact : rup q11EdgeS004G018082P03AtanRatio = q11EdgeS004G018082P03AtanUp := by
  have hBridge1 : q11EdgeS004G018082P03AtanRatio = N3.frac (14430380079511068049) (1313674203309727863902) := rfl
  have hInt2 : 0 < (1313674203309727863902 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12077858156 : Int)-1) * 1313674203309727863902 < (14430380079511068049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192054064904793708213 rfl
  have hInt4 : (14430380079511068049 : Int) * 1099511627776 ≤ (12077858156 : Int) * 1313674203309727863902 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121620138404934155688 rfl
  have hBridge5 : (rup q11EdgeS004G018082P03AtanRatio) = N3.frac (12077858156) 1099511627776 := root129_rup_cert (12077858156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P03AtanUp = N3.frac (3019464539) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12077858156 : Int) * 274877906944 = (3019464539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082P03AtanRatio) = q11EdgeS004G018082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082P03AtanH0 : Rat := ((162675199479234462717482788414621449963133508107677193182381953973171729908613965844658843509130672878142008931442854149163 : Rat) / (63 * 2 ^ 400))
def q11EdgeS004G018082P03AtanH1 : Rat := ((44852480532758043293157066450184856959433743077337935414036004545812524667211315932587570622096381 : Rat) / (63 * 2 ^ 320))
def q11EdgeS004G018082P03AtanH2 : Rat := ((111301772159040004810273994291005942516277485641992982871157045115908352263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G018082P03AtanH3 : Rat := ((13152280396371038974328045208087805260220266436109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G018082P03AtanH4 : Rat := ((1208806467622037292884701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G018082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P03AtanP1 : Rat := ((145874657612300004025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G018082P03AtanP2 : Rat := ((21279415733505755511402283779015016200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G018082P03AtanP3 : Rat := ((3104127484314941832026890162272763577400701690803127707515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G018082P03AtanP4 : Rat := ((452813533959372290862026225315919447563266352295549353177617519810031210250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G018082P03AtanP5 : Rat := ((66054019228539013530700437824256594533513999580318188474068752719720361874163243809580425945322265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G018082P03AtanP6 : Rat := ((9635607438879409449411150717080664548426004768980474634938807810860030822720947625154528676800937392391803297109619140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G018082P03AtanH6_exact : hsum (-q11EdgeS004G018082P03AtanDown ^ 2) 6 0 = q11EdgeS004G018082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge8 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (-145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082P03AtanH5_exact : hsum (-q11EdgeS004G018082P03AtanDown ^ 2) 5 1 = q11EdgeS004G018082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge8 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (-145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-145874657612300004025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH6)) = q11EdgeS004G018082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P03AtanDown ^ 2) 5 0 q11EdgeS004G018082P03AtanH6 q11EdgeS004G018082P03AtanH5 q11EdgeS004G018082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f73facabf5aff8ed : q11EdgeS004G018082P03AtanH4 = N3.frac (1208806467622037292884701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanH4_exact : hsum (-q11EdgeS004G018082P03AtanDown ^ 2) 4 2 = q11EdgeS004G018082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge8 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (-145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P03AtanH4 = N3.frac (1208806467622037292884701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f73facabf5aff8ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-145874657612300004025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-13261332510209091275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH5) = N3.frac (-13261332510209091275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-13261332510209091275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208806467622037292884701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH5)) = N3.frac (1208806467622037292884701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208806467622037292884701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208806467622037292884701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH5)) = q11EdgeS004G018082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P03AtanDown ^ 2) 4 1 q11EdgeS004G018082P03AtanH5 q11EdgeS004G018082P03AtanH4 q11EdgeS004G018082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5259cc0de5ab3ae5 : q11EdgeS004G018082P03AtanH3 = N3.frac (13152280396371038974328045208087805260220266436109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanH3_exact : hsum (-q11EdgeS004G018082P03AtanDown ^ 2) 3 3 = q11EdgeS004G018082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge8 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (-145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P03AtanH3 = N3.frac (13152280396371038974328045208087805260220266436109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5259cc0de5ab3ae5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P03AtanH4 = N3.frac (1208806467622037292884701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f73facabf5aff8ed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-145874657612300004025 : Int) * (1208806467622037292884701 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-176334229583898500731183765534559526160921525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH4) = N3.frac (-176334229583898500731183765534559526160921525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-176334229583898500731183765534559526160921525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13152280396371038974328045208087805260220266436109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH4)) = N3.frac (13152280396371038974328045208087805260220266436109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13152280396371038974328045208087805260220266436109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13152280396371038974328045208087805260220266436109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH4)) = q11EdgeS004G018082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P03AtanDown ^ 2) 3 2 q11EdgeS004G018082P03AtanH4 q11EdgeS004G018082P03AtanH3 q11EdgeS004G018082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c0c7f6609c3e411a : q11EdgeS004G018082P03AtanH2 = N3.frac (111301772159040004810273994291005942516277485641992982871157045115908352263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanH2_exact : hsum (-q11EdgeS004G018082P03AtanDown ^ 2) 2 4 = q11EdgeS004G018082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge8 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (-145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P03AtanH2 = N3.frac (111301772159040004810273994291005942516277485641992982871157045115908352263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0c7f6609c3e411a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P03AtanH3 = N3.frac (13152280396371038974328045208087805260220266436109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5259cc0de5ab3ae5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-145874657612300004025 : Int) * (13152280396371038974328045208087805260220266436109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-1918584399641590694749651159584796170799972234202298100829113105338725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH3) = N3.frac (-1918584399641590694749651159584796170799972234202298100829113105338725) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-1918584399641590694749651159584796170799972234202298100829113105338725 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111301772159040004810273994291005942516277485641992982871157045115908352263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH3)) = N3.frac (111301772159040004810273994291005942516277485641992982871157045115908352263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111301772159040004810273994291005942516277485641992982871157045115908352263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111301772159040004810273994291005942516277485641992982871157045115908352263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH3)) = q11EdgeS004G018082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P03AtanDown ^ 2) 2 3 q11EdgeS004G018082P03AtanH3 q11EdgeS004G018082P03AtanH2 q11EdgeS004G018082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8c02546c85d66c89 : q11EdgeS004G018082P03AtanH1 = N3.frac (44852480532758043293157066450184856959433743077337935414036004545812524667211315932587570622096381) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanH1_exact : hsum (-q11EdgeS004G018082P03AtanDown ^ 2) 1 5 = q11EdgeS004G018082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge8 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (-145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P03AtanH1 = N3.frac (44852480532758043293157066450184856959433743077337935414036004545812524667211315932587570622096381) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c02546c85d66c89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P03AtanH2 = N3.frac (111301772159040004810273994291005942516277485641992982871157045115908352263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c0c7f6609c3e411a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-145874657612300004025 : Int) * (111301772159040004810273994291005942516277485641992982871157045115908352263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-3247221581068437138389379375737447223051892151772754851869218454089574182135617894633203571715 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH2) = N3.frac (-3247221581068437138389379375737447223051892151772754851869218454089574182135617894633203571715) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-3247221581068437138389379375737447223051892151772754851869218454089574182135617894633203571715 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44852480532758043293157066450184856959433743077337935414036004545812524667211315932587570622096381 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH2)) = N3.frac (44852480532758043293157066450184856959433743077337935414036004545812524667211315932587570622096381) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44852480532758043293157066450184856959433743077337935414036004545812524667211315932587570622096381 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44852480532758043293157066450184856959433743077337935414036004545812524667211315932587570622096381 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH2)) = q11EdgeS004G018082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P03AtanDown ^ 2) 1 4 q11EdgeS004G018082P03AtanH2 q11EdgeS004G018082P03AtanH1 q11EdgeS004G018082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8fc4e1085024444a : q11EdgeS004G018082P03AtanH0 = N3.frac (162675199479234462717482788414621449963133508107677193182381953973171729908613965844658843509130672878142008931442854149163) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanH0_exact : hsum (-q11EdgeS004G018082P03AtanDown ^ 2) 0 6 = q11EdgeS004G018082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge8 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (-145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P03AtanH0 = N3.frac (162675199479234462717482788414621449963133508107677193182381953973171729908613965844658843509130672878142008931442854149163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fc4e1085024444a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P03AtanH1 = N3.frac (44852480532758043293157066450184856959433743077337935414036004545812524667211315932587570622096381) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c02546c85d66c89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-145874657612300004025 : Int) * (44852480532758043293157066450184856959433743077337935414036004545812524667211315932587570622096381 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-6542840240778430840119421568298119637956840563888125949585488889070278447029417008813747518010502319890902840237933525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH1) = N3.frac (-6542840240778430840119421568298119637956840563888125949585488889070278447029417008813747518010502319890902840237933525) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-6542840240778430840119421568298119637956840563888125949585488889070278447029417008813747518010502319890902840237933525 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162675199479234462717482788414621449963133508107677193182381953973171729908613965844658843509130672878142008931442854149163 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH1)) = N3.frac (162675199479234462717482788414621449963133508107677193182381953973171729908613965844658843509130672878142008931442854149163) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162675199479234462717482788414621449963133508107677193182381953973171729908613965844658843509130672878142008931442854149163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162675199479234462717482788414621449963133508107677193182381953973171729908613965844658843509130672878142008931442854149163 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P03AtanDown ^ 2)) * q11EdgeS004G018082P03AtanH1)) = q11EdgeS004G018082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P03AtanDown ^ 2) 0 5 q11EdgeS004G018082P03AtanH1 q11EdgeS004G018082P03AtanH0 q11EdgeS004G018082P03AtanH1_exact hBridge33
theorem q11EdgeS004G018082P03AtanP0_exact : (q11EdgeS004G018082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G018082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ff2ac56dbf0800d2 : q11EdgeS004G018082P03AtanP1 = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanP1_exact : (q11EdgeS004G018082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G018082P03AtanP1 = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff2ac56dbf0800d2
  have hBridge2 : q11EdgeS004G018082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge10 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (145874657612300004025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P03AtanP0 * (q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145874657612300004025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (145874657612300004025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P03AtanP0 * (q11EdgeS004G018082P03AtanDown ^ 2)) = q11EdgeS004G018082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03AtanDown ^ 2) 0 q11EdgeS004G018082P03AtanP0 q11EdgeS004G018082P03AtanP1 q11EdgeS004G018082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d52b770d2d2e9290 : q11EdgeS004G018082P03AtanP2 = N3.frac (21279415733505755511402283779015016200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanP2_exact : (q11EdgeS004G018082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G018082P03AtanP2 = N3.frac (21279415733505755511402283779015016200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d52b770d2d2e9290
  have hBridge2 : q11EdgeS004G018082P03AtanP1 = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff2ac56dbf0800d2
  have hBridge3 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge10 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145874657612300004025 : Int) * (145874657612300004025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21279415733505755511402283779015016200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P03AtanP1 * (q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (21279415733505755511402283779015016200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21279415733505755511402283779015016200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21279415733505755511402283779015016200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P03AtanP1 * (q11EdgeS004G018082P03AtanDown ^ 2)) = q11EdgeS004G018082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03AtanDown ^ 2) 1 q11EdgeS004G018082P03AtanP1 q11EdgeS004G018082P03AtanP2 q11EdgeS004G018082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c8117f4da56d3ee : q11EdgeS004G018082P03AtanP3 = N3.frac (3104127484314941832026890162272763577400701690803127707515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanP3_exact : (q11EdgeS004G018082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G018082P03AtanP3 = N3.frac (3104127484314941832026890162272763577400701690803127707515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c8117f4da56d3ee
  have hBridge2 : q11EdgeS004G018082P03AtanP2 = N3.frac (21279415733505755511402283779015016200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d52b770d2d2e9290
  have hBridge3 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge10 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21279415733505755511402283779015016200625 : Int) * (145874657612300004025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3104127484314941832026890162272763577400701690803127707515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P03AtanP2 * (q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (3104127484314941832026890162272763577400701690803127707515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3104127484314941832026890162272763577400701690803127707515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3104127484314941832026890162272763577400701690803127707515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P03AtanP2 * (q11EdgeS004G018082P03AtanDown ^ 2)) = q11EdgeS004G018082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03AtanDown ^ 2) 2 q11EdgeS004G018082P03AtanP2 q11EdgeS004G018082P03AtanP3 q11EdgeS004G018082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e43dc764c7cc18b8 : q11EdgeS004G018082P03AtanP4 = N3.frac (452813533959372290862026225315919447563266352295549353177617519810031210250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanP4_exact : (q11EdgeS004G018082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G018082P03AtanP4 = N3.frac (452813533959372290862026225315919447563266352295549353177617519810031210250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e43dc764c7cc18b8
  have hBridge2 : q11EdgeS004G018082P03AtanP3 = N3.frac (3104127484314941832026890162272763577400701690803127707515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c8117f4da56d3ee
  have hBridge3 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge10 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3104127484314941832026890162272763577400701690803127707515625 : Int) * (145874657612300004025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (452813533959372290862026225315919447563266352295549353177617519810031210250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P03AtanP3 * (q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (452813533959372290862026225315919447563266352295549353177617519810031210250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (452813533959372290862026225315919447563266352295549353177617519810031210250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (452813533959372290862026225315919447563266352295549353177617519810031210250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P03AtanP3 * (q11EdgeS004G018082P03AtanDown ^ 2)) = q11EdgeS004G018082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03AtanDown ^ 2) 3 q11EdgeS004G018082P03AtanP3 q11EdgeS004G018082P03AtanP4 q11EdgeS004G018082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a6c019a78794d684 : q11EdgeS004G018082P03AtanP5 = N3.frac (66054019228539013530700437824256594533513999580318188474068752719720361874163243809580425945322265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanP5_exact : (q11EdgeS004G018082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G018082P03AtanP5 = N3.frac (66054019228539013530700437824256594533513999580318188474068752719720361874163243809580425945322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6c019a78794d684
  have hBridge2 : q11EdgeS004G018082P03AtanP4 = N3.frac (452813533959372290862026225315919447563266352295549353177617519810031210250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e43dc764c7cc18b8
  have hBridge3 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge10 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (452813533959372290862026225315919447563266352295549353177617519810031210250390625 : Int) * (145874657612300004025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (66054019228539013530700437824256594533513999580318188474068752719720361874163243809580425945322265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P03AtanP4 * (q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (66054019228539013530700437824256594533513999580318188474068752719720361874163243809580425945322265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66054019228539013530700437824256594533513999580318188474068752719720361874163243809580425945322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (66054019228539013530700437824256594533513999580318188474068752719720361874163243809580425945322265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P03AtanP4 * (q11EdgeS004G018082P03AtanDown ^ 2)) = q11EdgeS004G018082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03AtanDown ^ 2) 4 q11EdgeS004G018082P03AtanP4 q11EdgeS004G018082P03AtanP5 q11EdgeS004G018082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_978bfc28f01cb020 : q11EdgeS004G018082P03AtanP6 = N3.frac (9635607438879409449411150717080664548426004768980474634938807810860030822720947625154528676800937392391803297109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanP6_exact : (q11EdgeS004G018082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G018082P03AtanP6 = N3.frac (9635607438879409449411150717080664548426004768980474634938807810860030822720947625154528676800937392391803297109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_978bfc28f01cb020
  have hBridge2 : q11EdgeS004G018082P03AtanP5 = N3.frac (66054019228539013530700437824256594533513999580318188474068752719720361874163243809580425945322265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a6c019a78794d684
  have hBridge3 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12077858155 : Int) * (12077858155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (145874657612300004025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P03AtanDown ^ 2) = (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanDown) := pow_two q11EdgeS004G018082P03AtanDown
  have hBridge10 : (q11EdgeS004G018082P03AtanDown ^ 2) = N3.frac (145874657612300004025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66054019228539013530700437824256594533513999580318188474068752719720361874163243809580425945322265625 : Int) * (145874657612300004025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9635607438879409449411150717080664548426004768980474634938807810860030822720947625154528676800937392391803297109619140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P03AtanP5 * (q11EdgeS004G018082P03AtanDown ^ 2)) = N3.frac (9635607438879409449411150717080664548426004768980474634938807810860030822720947625154528676800937392391803297109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9635607438879409449411150717080664548426004768980474634938807810860030822720947625154528676800937392391803297109619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9635607438879409449411150717080664548426004768980474634938807810860030822720947625154528676800937392391803297109619140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P03AtanP5 * (q11EdgeS004G018082P03AtanDown ^ 2)) = q11EdgeS004G018082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P03AtanDown ^ 2) 5 q11EdgeS004G018082P03AtanP5 q11EdgeS004G018082P03AtanP6 q11EdgeS004G018082P03AtanP5_exact hBridge19
def q11EdgeS004G018082P03AtanSeries : QI := ⟨((30878363700487963723994460122991344067700405626137398749360356676324867432778660358077449627366304967262364679659291953669294907797380984613370956856736335195 : Rat) / (819 * 2 ^ 520)), ((30878363703044675786703272424057857588991783330015856792780033786206695233276132088328146061308460970367491642903111809734412471264580177758692846782841895589 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS004G018082P03AtanShifted : QI := ⟨((636221990090028827702293825198009780449051844719990247781717916305938495801322669519789378035301622898269943856842032411588550509879723162339047974826196950038314827107023383 : Rat) / (390529632568359375 * 2 ^ 520)), ((127244398018249592603591999725775394943987506898815086048299484489643291445959085802607775697043644449310486262832514519916159847438553981195181129695386706562233074272380821 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS004G018082P03AtanPositive : QI := ⟨((293871474317395806123189248053595486091093089718129033186023830540767929539217307881185059715681580123174546937128450832997098615465665935297614724461248641501129102675728491 : Rat) / (78105926513671875 * 2 ^ 520)), ((1469357371588198165938314680968511975205203144268984857654062233435390784281026337975351632976463071115278717657000083114744182290392555665516303628734680132555186217872770537 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G018082P03AtanValue : QI := ⟨((1205245516491 : Rat) / 1099511627776), ((1205245516493 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0334bee88a339258 : q11EdgeS004G018082P03AtanSeries.lo = N3.frac (30878363700487963723994460122991344067700405626137398749360356676324867432778660358077449627366304967262364679659291953669294907797380984613370956856736335195) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee3a61545fcabe90 : q11EdgeS004G018082P03AtanSeries.hi = N3.frac (30878363703044675786703272424057857588991783330015856792780033786206695233276132088328146061308460970367491642903111809734412471264580177758692846782841895589) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanSeries_exact : atser q11EdgeS004G018082P03AtanRatio = q11EdgeS004G018082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082P03AtanRatio q11EdgeS004G018082P03AtanDown q11EdgeS004G018082P03AtanUp q11EdgeS004G018082P03AtanH0 q11EdgeS004G018082P03AtanP6 q11EdgeS004G018082P03AtanSeries
    q11EdgeS004G018082P03AtanDown_exact q11EdgeS004G018082P03AtanUp_exact q11EdgeS004G018082P03AtanH0_exact q11EdgeS004G018082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P03AtanDown = N3.frac (12077858155) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G018082P03AtanUp = N3.frac (3019464539) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G018082P03AtanH0 = N3.frac (162675199479234462717482788414621449963133508107677193182381953973171729908613965844658843509130672878142008931442854149163) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fc4e1085024444a
  have hBridge7 : q11EdgeS004G018082P03AtanP6 = N3.frac (9635607438879409449411150717080664548426004768980474634938807810860030822720947625154528676800937392391803297109619140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_978bfc28f01cb020
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12077858155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12077858155 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G018082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (12077858155 : Int) * (162675199479234462717482788414621449963133508107677193182381953973171729908613965844658843509130672878142008931442854149163 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (1964767984646523708689392957125675200675156490252067605785342285119706829292210592123804276269622714381904783820709911901943925974265 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanH0) = N3.frac (1964767984646523708689392957125675200675156490252067605785342285119706829292210592123804276269622714381904783820709911901943925974265) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12077858155 : Int) * (9635607438879409449411150717080664548426004768980474634938807810860030822720947625154528676800937392391803297109619140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (116377499884048339480154526636226802109026414113099716605366327844373520835751556563800507314281560996343776407151301466541748046875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanP6) = N3.frac (116377499884048339480154526636226802109026414113099716605366327844373520835751556563800507314281560996343776407151301466541748046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (116377499884048339480154526636226802109026414113099716605366327844373520835751556563800507314281560996343776407151301466541748046875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (116377499884048339480154526636226802109026414113099716605366327844373520835751556563800507314281560996343776407151301466541748046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanP6) / (13 : Rat)) = N3.frac (116377499884048339480154526636226802109026414113099716605366327844373520835751556563800507314281560996343776407151301466541748046875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((1964767984646523708689392957125675200675156490252067605785342285119706829292210592123804276269622714381904783820709911901943925974265 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (116377499884048339480154526636226802109026414113099716605366327844373520835751556563800507314281560996343776407151301466541748046875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (30878363700487963723994460122991344067700405626137398749360356676324867432778660358077449627366304967262364679659291953669294907797380984613370956856736335195 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanH0) - ((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanP6) / (13 : Rat))) = N3.frac (30878363700487963723994460122991344067700405626137398749360356676324867432778660358077449627366304967262364679659291953669294907797380984613370956856736335195) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((1964767984646523708689392957125675200675156490252067605785342285119706829292210592123804276269622714381904783820709911901943925974265 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (116377499884048339480154526636226802109026414113099716605366327844373520835751556563800507314281560996343776407151301466541748046875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (30878363700487963723994474786556329457791180125607754913937422413653045683342952634234758018429930271958491718523213553145980447113208285677355741116990241445 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanH0) + ((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanP6) / (13 : Rat))) = N3.frac (30878363700487963723994474786556329457791180125607754913937422413653045683342952634234758018429930271958491718523213553145980447113208285677355741116990241445) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3019464539 : Int) * 1099511627776 - (12077858155 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G018082P03AtanUp - q11EdgeS004G018082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((30878363700487963723994474786556329457791180125607754913937422413653045683342952634234758018429930271958491718523213553145980447113208285677355741116990241445 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (30878363703044675786703272424057857588991783330015856792780033786206695233276132088328146061308460970367491642903111809734412471264580177758692846782841895589 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanH0) + ((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P03AtanUp - q11EdgeS004G018082P03AtanDown)) = N3.frac (30878363703044675786703272424057857588991783330015856792780033786206695233276132088328146061308460970367491642903111809734412471264580177758692846782841895589) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G018082P03AtanSeries.lo = N3.frac (30878363700487963723994460122991344067700405626137398749360356676324867432778660358077449627366304967262364679659291953669294907797380984613370956856736335195) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0334bee88a339258
  have hBridge52 : q11EdgeS004G018082P03AtanSeries.hi = N3.frac (30878363703044675786703272424057857588991783330015856792780033786206695233276132088328146061308460970367491642903111809734412471264580177758692846782841895589) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee3a61545fcabe90
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (30878363700487963723994460122991344067700405626137398749360356676324867432778660358077449627366304967262364679659291953669294907797380984613370956856736335195 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (30878363700487963723994460122991344067700405626137398749360356676324867432778660358077449627366304967262364679659291953669294907797380984613370956856736335195 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanH0) - ((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanP6) / (13 : Rat))) = q11EdgeS004G018082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (30878363703044675786703272424057857588991783330015856792780033786206695233276132088328146061308460970367491642903111809734412471264580177758692846782841895589 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (30878363703044675786703272424057857588991783330015856792780033786206695233276132088328146061308460970367491642903111809734412471264580177758692846782841895589 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanH0) + ((q11EdgeS004G018082P03AtanDown * q11EdgeS004G018082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P03AtanUp - q11EdgeS004G018082P03AtanDown)) = q11EdgeS004G018082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a0f4c0d7f30865c7 : q11EdgeS004G018082P03AtanShifted.lo = N3.frac (636221990090028827702293825198009780449051844719990247781717916305938495801322669519789378035301622898269943856842032411588550509879723162339047974826196950038314827107023383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e50bbdc71444888 : q11EdgeS004G018082P03AtanShifted.hi = N3.frac (127244398018249592603591999725775394943987506898815086048299484489643291445959085802607775697043644449310486262832514519916159847438553981195181129695386706562233074272380821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanShifted_exact : atanS q11EdgeS004G018082P03AtanReduced = q11EdgeS004G018082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082P03AtanReduced q11EdgeS004G018082P03AtanRatio q11EdgeS004G018082P03AtanIndex q11EdgeS004G018082P03AtanSeries q11EdgeS004G018082P03AtanShifted
    q11EdgeS004G018082P03AtanIndex_exact q11EdgeS004G018082P03AtanRatio_exact q11EdgeS004G018082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082P03AtanSeries.lo = N3.frac (30878363700487963723994460122991344067700405626137398749360356676324867432778660358077449627366304967262364679659291953669294907797380984613370956856736335195) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0334bee88a339258
  have hBridge9 : q11EdgeS004G018082P03AtanSeries.hi = N3.frac (30878363703044675786703272424057857588991783330015856792780033786206695233276132088328146061308460970367491642903111809734412471264580177758692846782841895589) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee3a61545fcabe90
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((463647609000806116214 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (30878363700487963723994460122991344067700405626137398749360356676324867432778660358077449627366304967262364679659291953669294907797380984613370956856736335195 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (636221990090028827702293825198009780449051844719990247781717916305938495801322669519789378035301622898269943856842032411588550509879723162339047974826196950038314827107023383 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G018082P03AtanSeries.lo) = N3.frac (636221990090028827702293825198009780449051844719990247781717916305938495801322669519789378035301622898269943856842032411588550509879723162339047974826196950038314827107023383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt18 : ((463647609000806116215 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (30878363703044675786703272424057857588991783330015856792780033786206695233276132088328146061308460970367491642903111809734412471264580177758692846782841895589 : Int) * 1000000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (127244398018249592603591999725775394943987506898815086048299484489643291445959085802607775697043644449310486262832514519916159847438553981195181129695386706562233074272380821 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G018082P03AtanSeries.hi) = N3.frac (127244398018249592603591999725775394943987506898815086048299484489643291445959085802607775697043644449310486262832514519916159847438553981195181129695386706562233074272380821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082P03AtanShifted.lo = N3.frac (636221990090028827702293825198009780449051844719990247781717916305938495801322669519789378035301622898269943856842032411588550509879723162339047974826196950038314827107023383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0f4c0d7f30865c7
  have hBridge21 : q11EdgeS004G018082P03AtanShifted.hi = N3.frac (127244398018249592603591999725775394943987506898815086048299484489643291445959085802607775697043644449310486262832514519916159847438553981195181129695386706562233074272380821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e50bbdc71444888
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (636221990090028827702293825198009780449051844719990247781717916305938495801322669519789378035301622898269943856842032411588550509879723162339047974826196950038314827107023383 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (636221990090028827702293825198009780449051844719990247781717916305938495801322669519789378035301622898269943856842032411588550509879723162339047974826196950038314827107023383 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G018082P03AtanSeries.lo) = q11EdgeS004G018082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt27 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt28 : (127244398018249592603591999725775394943987506898815086048299484489643291445959085802607775697043644449310486262832514519916159847438553981195181129695386706562233074272380821 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (127244398018249592603591999725775394943987506898815086048299484489643291445959085802607775697043644449310486262832514519916159847438553981195181129695386706562233074272380821 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G018082P03AtanSeries.hi) = q11EdgeS004G018082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d0ce9a654a55213b : q11EdgeS004G018082P03AtanPositive.lo = N3.frac (293871474317395806123189248053595486091093089718129033186023830540767929539217307881185059715681580123174546937128450832997098615465665935297614724461248641501129102675728491) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_912b55f8c04594a5 : q11EdgeS004G018082P03AtanPositive.hi = N3.frac (1469357371588198165938314680968511975205203144268984857654062233435390784281026337975351632976463071115278717657000083114744182290392555665516303628734680132555186217872770537) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G018082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P03AtanPositive_exact : atanP q11EdgeS004G018082P03AtanMagnitude = q11EdgeS004G018082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082P03AtanMagnitude q11EdgeS004G018082P03AtanReduced q11EdgeS004G018082P03AtanShifted q11EdgeS004G018082P03AtanPositive
    q11EdgeS004G018082P03AtanReduced_exact q11EdgeS004G018082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P03AtanMagnitude = N3.frac (522583605307988931951) (268506992693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (268506992693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268506992693749999999 rfl
  have hInt7 : (1 : Int) * 268506992693750000000 < (522583605307988931951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254076612614238931950 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082P03AtanShifted.lo = N3.frac (636221990090028827702293825198009780449051844719990247781717916305938495801322669519789378035301622898269943856842032411588550509879723162339047974826196950038314827107023383) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0f4c0d7f30865c7
  have hBridge24 : q11EdgeS004G018082P03AtanShifted.hi = N3.frac (127244398018249592603591999725775394943987506898815086048299484489643291445959085802607775697043644449310486262832514519916159847438553981195181129695386706562233074272380821) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e50bbdc71444888
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) - (127244398018249592603591999725775394943987506898815086048299484489643291445959085802607775697043644449310486262832514519916159847438553981195181129695386706562233074272380821 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (293871474317395806123189248053595486091093089718129033186023830540767929539217307881185059715681580123174546937128450832997098615465665935297614724461248641501129102675728491 : Int) * 100000000000000000000 * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P03AtanShifted.hi) = N3.frac (293871474317395806123189248053595486091093089718129033186023830540767929539217307881185059715681580123174546937128450832997098615465665935297614724461248641501129102675728491) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (636221990090028827702293825198009780449051844719990247781717916305938495801322669519789378035301622898269943856842032411588550509879723162339047974826196950038314827107023383 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1469357371588198165938314680968511975205203144268984857654062233435390784281026337975351632976463071115278717657000083114744182290392555665516303628734680132555186217872770537 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P03AtanShifted.lo) = N3.frac (1469357371588198165938314680968511975205203144268984857654062233435390784281026337975351632976463071115278717657000083114744182290392555665516303628734680132555186217872770537) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082P03AtanPositive.lo = N3.frac (293871474317395806123189248053595486091093089718129033186023830540767929539217307881185059715681580123174546937128450832997098615465665935297614724461248641501129102675728491) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0ce9a654a55213b
  have hBridge46 : q11EdgeS004G018082P03AtanPositive.hi = N3.frac (1469357371588198165938314680968511975205203144268984857654062233435390784281026337975351632976463071115278717657000083114744182290392555665516303628734680132555186217872770537) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_912b55f8c04594a5
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (293871474317395806123189248053595486091093089718129033186023830540767929539217307881185059715681580123174546937128450832997098615465665935297614724461248641501129102675728491 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (293871474317395806123189248053595486091093089718129033186023830540767929539217307881185059715681580123174546937128450832997098615465665935297614724461248641501129102675728491 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P03AtanShifted.hi) = q11EdgeS004G018082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1469357371588198165938314680968511975205203144268984857654062233435390784281026337975351632976463071115278717657000083114744182290392555665516303628734680132555186217872770537 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1469357371588198165938314680968511975205203144268984857654062233435390784281026337975351632976463071115278717657000083114744182290392555665516303628734680132555186217872770537 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P03AtanShifted.lo) = q11EdgeS004G018082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082P03AtanValue_exact : atanI q11EdgeS004G018082P03AtanArgument = q11EdgeS004G018082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082P03AtanArgument q11EdgeS004G018082P03AtanMagnitude q11EdgeS004G018082P03AtanPositive q11EdgeS004G018082P03AtanValue
    q11EdgeS004G018082P03AtanMagnitude_exact q11EdgeS004G018082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P03AtanArgument = N3.frac (522583605307988931951) (268506992693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (268506992693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268506992693749999999 rfl
  have hInt7 : (0 : Int) * 268506992693750000000 ≤ (522583605307988931951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 522583605307988931951 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P03AtanPositive.lo = N3.frac (293871474317395806123189248053595486091093089718129033186023830540767929539217307881185059715681580123174546937128450832997098615465665935297614724461248641501129102675728491) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0ce9a654a55213b
  have hBridge10 : q11EdgeS004G018082P03AtanPositive.hi = N3.frac (1469357371588198165938314680968511975205203144268984857654062233435390784281026337975351632976463071115278717657000083114744182290392555665516303628734680132555186217872770537) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_912b55f8c04594a5
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1205245516491 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (293871474317395806123189248053595486091093089718129033186023830540767929539217307881185059715681580123174546937128450832997098615465665935297614724461248641501129102675728491 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14833038043436954925912105360857972831215105665135323637419517785500014450747982233072542191276013021699877628055885217971132179037260401323757158046577424916470226030166016 rfl
  have hInt13 : (293871474317395806123189248053595486091093089718129033186023830540767929539217307881185059715681580123174546937128450832997098615465665935297614724461248641501129102675728491 : Int) * 1099511627776 < ((1205245516491 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 253257652743257064228168130809322397735327877905791682621262045261573343474794863811867278370215537448957741801991284597683761132070753289743849251523316975083529773969833983 rfl
  have hBridge14 : (rdn q11EdgeS004G018082P03AtanPositive.lo) = N3.frac (1205245516491) 1099511627776 := root129_rdn_cert (1205245516491 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1205245516493 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1469357371588198165938314680968511975205203144268984857654062233435390784281026337975351632976463071115278717657000083114744182290392555665516303628734680132555186217872770537 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 74165199060257417114826397056596335641955562933733915213660841582196894661530761467205252604009490666194984500596476067920796369598924335538381258948024564090917203803635711 rfl
  have hInt17 : (1469357371588198165938314680968511975205203144268984857654062233435390784281026337975351632976463071115278717657000083114744182290392555665516303628734680132555186217872770537 : Int) * 1099511627776 ≤ (1205245516493 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1266288254873212678655574783794305517190759354920901116079746973653169894966183468757493850203448261687093112649639373010353670185941144119799650788901447435909082796196364288 rfl
  have hBridge18 : (rup q11EdgeS004G018082P03AtanPositive.hi) = N3.frac (1205245516493) 1099511627776 := root129_rup_cert (1205245516493 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082P03AtanValue.lo = N3.frac (1205245516491) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G018082P03AtanValue.hi = N3.frac (1205245516493) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1205245516491 : Int) * 1099511627776 = (1205245516491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082P03AtanPositive.lo) = q11EdgeS004G018082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1205245516493 : Int) * 1099511627776 = (1205245516493 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082P03AtanPositive.hi) = q11EdgeS004G018082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082P03 : EV := ⟨⟨((101259294483 : Rat) / 1099511627776), ((50629648005 : Rat) / 549755813888)⟩, ⟨((1098649847603 : Rat) / 2199023255552), ((1098649849683 : Rat) / 2199023255552)⟩, ⟨((1205245516491 : Rat) / 1099511627776), ((1205245516493 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G018082P03AtU_exact : edge q11EdgeS004G018082P03U q11EdgeS004G018082Y = q11EdgeS004G018082P03 := by
  refine q11Edge082_exact q11EdgeS004G018082P03U q11EdgeS004G018082Y q11EdgeS004G018082P03LogArgument q11EdgeS004G018082P03AtanArgument q11EdgeS004G018082P03LogValue q11EdgeS004G018082P03AtanValue q11EdgeS004G018082P03
    q11EdgeS004G018082P03LogArgument_exact q11EdgeS004G018082P03AtanArgument_exact q11EdgeS004G018082P03LogValue_exact q11EdgeS004G018082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P03U = N3.frac (522583605307988931951) (356493672203316651250) := rfl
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
  have hInt17 : 0 < (356493672203316651250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356493672203316651249 rfl
  have hInt18 : (0 : Int) * 356493672203316651250 ≤ (522583605307988931951 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 522583605307988931951 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082P03LogValue.lo = N3.frac (1098649847603) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G018082P03LogValue.hi = N3.frac (1098649849683) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1098649847603 : Int) * (2199023255552 : Int) = (1098649847603 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.lo) = N3.frac (1098649847603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1098649849683 : Int) * (2199023255552 : Int) = (1098649849683 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.hi) = N3.frac (1098649849683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082P03AtanValue.lo = N3.frac (1205245516491) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G018082P03AtanValue.hi = N3.frac (1205245516493) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1098649847603 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1100373407949 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1100373407949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356493672203316651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (783937875632224911283705610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (522583605307988931951 : Int) * (-1100373407949 : Int) * (783937875632224911283705610240000 : Int) = (-575037102711026906806494523478499 : Int) * 356493672203316651250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.lo) - (1 : Rat))) = N3.frac (-575037102711026906806494523478499) (783937875632224911283705610240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (1205245516491 : Int) * (4899611722701405695523160064 : Int) = (4045210613632798526720390625 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082P03AtanValue.lo) = N3.frac (4045210613632798526720390625) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (783937875632224911283705610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (783937875632224911283705610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-575037102711026906806494523478499 : Int) * 4899611722701405695523160064 + (4045210613632798526720390625 : Int) * 783937875632224911283705610240000) * (783937875632224911283705610240000 : Int) = (72196595470220857468767976521501 : Int) * 783937875632224911283705610240000 * 4899611722701405695523160064 := rfl
  have hBridge57 : ((q11EdgeS004G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P03AtanValue.lo)) = N3.frac (72196595470220857468767976521501) (783937875632224911283705610240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1098649849683 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1100373405869 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1100373405869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356493672203316651250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (783937875632224911283705610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (522583605307988931951 : Int) * (-1100373405869 : Int) * (783937875632224911283705610240000 : Int) = (-575037101624053007765877545020419 : Int) * 356493672203316651250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.hi) - (1 : Rat))) = N3.frac (-575037101624053007765877545020419) (783937875632224911283705610240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (1205245516493 : Int) * (4899611722701405695523160064 : Int) = (4045210613639511201537734375 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082P03AtanValue.hi) = N3.frac (4045210613639511201537734375) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (783937875632224911283705610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (783937875632224911283705610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-575037101624053007765877545020419 : Int) * 4899611722701405695523160064 + (4045210613639511201537734375 : Int) * 783937875632224911283705610240000) * (783937875632224911283705610240000 : Int) = (72196596558268784480159954979581 : Int) * 783937875632224911283705610240000 * 4899611722701405695523160064 := rfl
  have hBridge77 : ((q11EdgeS004G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P03AtanValue.hi)) = N3.frac (72196596558268784480159954979581) (783937875632224911283705610240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (783937875632224911283705610240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (101259294483 : Int) * 783937875632224911283705610240000 ≤ (72196595470220857468767976521501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327031033546268999645934466891776 rfl
  have hInt80 : (72196595470220857468767976521501 : Int) * 1099511627776 < ((101259294483 : Int)+1) * 783937875632224911283705610240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456906842085955911637771143348223 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P03AtanValue.lo))) = N3.frac (101259294483) 1099511627776 := root129_rdn_cert (101259294483 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (783937875632224911283705610240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((101259296010 : Int)-1) * 783937875632224911283705610240000 < (72196596558268784480159954979581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359180145369087510743840620281855 rfl
  have hInt84 : (72196596558268784480159954979581 : Int) * 1099511627776 ≤ (101259296010 : Int) * 783937875632224911283705610240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424757730263137400539864989958144 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P03AtanValue.hi))) = N3.frac (101259296010) 1099511627776 := root129_rup_cert (101259296010 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082P03.g.lo = N3.frac (101259294483) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (101259294483 : Int) * 1099511627776 = (101259294483 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P03AtanValue.lo))) = q11EdgeS004G018082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082P03.g.hi = N3.frac (50629648005) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (101259296010 : Int) * 549755813888 = (50629648005 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P03AtanValue.hi))) = q11EdgeS004G018082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082P03.l.lo = N3.frac (1098649847603) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1098649847603 : Int) * 2199023255552 = (1098649847603 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.lo) = q11EdgeS004G018082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082P03.l.hi = N3.frac (1098649849683) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1098649849683 : Int) * 2199023255552 = (1098649849683 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P03LogValue.hi) = q11EdgeS004G018082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082P03.a.lo = N3.frac (1205245516491) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1205245516491 : Int) * 1099511627776 = (1205245516491 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G018082P03AtanValue.lo = q11EdgeS004G018082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082P03.a.hi = N3.frac (1205245516493) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1205245516493 : Int) * 1099511627776 = (1205245516493 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G018082P03AtanValue.hi = q11EdgeS004G018082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082P03_exact : edge (q11EdgeS004G018082X - pinnedEdge 3) q11EdgeS004G018082Y = q11EdgeS004G018082P03 := by
  rw [q11EdgeS004G018082P03U_exact]
  exact q11EdgeS004G018082P03AtU_exact

end Li2Lean.P0.Q11Data
end
