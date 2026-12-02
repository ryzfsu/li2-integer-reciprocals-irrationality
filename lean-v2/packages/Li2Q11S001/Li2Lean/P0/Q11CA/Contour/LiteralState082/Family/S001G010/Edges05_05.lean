/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082P05U : Rat := ((239040688710894768037 : Rat) / 156484648155584502500)
def q11EdgeS001G010082P05LogArgument : Rat := ((57332719358238376143490212634380036833369 : Rat) / 24487445108377076240141777418172506250000)
def q11EdgeS001G010082P05AtanArgument : Rat := ((239040688710894768037 : Rat) / 13866091693750000000)
theorem q11EdgeS001G010082P05U_exact : q11EdgeS001G010082X - pinnedEdge 5 = q11EdgeS001G010082P05U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 32 - (28 : Int) * 312969296311169005000) * (156484648155584502500 : Int) = (239040688710894768037 : Int) * 312969296311169005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G010082X - pinnedEdge 5) = N3.frac (239040688710894768037) (156484648155584502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082P05U = N3.frac (239040688710894768037) (156484648155584502500) := rfl
  have hInt9 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (239040688710894768037 : Int) * 156484648155584502500 = (239040688710894768037 : Int) * 156484648155584502500 := rfl
  have hBridge12 : (q11EdgeS001G010082X - pinnedEdge 5) = q11EdgeS001G010082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082P05LogArgument_exact : q11EdgeS001G010082P05U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082P05LogArgument := by
  have hBridge1 : q11EdgeS001G010082P05U = N3.frac (239040688710894768037) (156484648155584502500) := rfl
  have hInt2 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239040688710894768037 : Int) * (239040688710894768037 : Int) * (24487445108377076240141777418172506250000 : Int) = (57140450859378893399701150134380036833369 : Int) * 156484648155584502500 * 156484648155584502500 := rfl
  have hBridge6 : (q11EdgeS001G010082P05U * q11EdgeS001G010082P05U) = N3.frac (57140450859378893399701150134380036833369) (24487445108377076240141777418172506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05U ^ 2) = (q11EdgeS001G010082P05U * q11EdgeS001G010082P05U) := pow_two q11EdgeS001G010082P05U
  have hBridge8 : (q11EdgeS001G010082P05U ^ 2) = N3.frac (57140450859378893399701150134380036833369) (24487445108377076240141777418172506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57140450859378893399701150134380036833369 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 24487445108377076240141777418172506250000) * (24487445108377076240141777418172506250000 : Int) = (57332719358238376143490212634380036833369 : Int) * 24487445108377076240141777418172506250000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082P05U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (57332719358238376143490212634380036833369) (24487445108377076240141777418172506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082P05LogArgument = N3.frac (57332719358238376143490212634380036833369) (24487445108377076240141777418172506250000) := rfl
  have hInt23 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57332719358238376143490212634380036833369 : Int) * 24487445108377076240141777418172506250000 = (57332719358238376143490212634380036833369 : Int) * 24487445108377076240141777418172506250000 := rfl
  have hBridge26 : ((q11EdgeS001G010082P05U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082P05AtanArgument_exact : q11EdgeS001G010082P05U / q11EdgeS001G010082Y = q11EdgeS001G010082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G010082P05U = N3.frac (239040688710894768037) (156484648155584502500) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (239040688710894768037 : Int) * 62593859262233801 * (13866091693750000000 : Int) = (239040688710894768037 : Int) * 156484648155584502500 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082P05U / q11EdgeS001G010082Y) = N3.frac (239040688710894768037) (13866091693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082P05AtanArgument = N3.frac (239040688710894768037) (13866091693750000000) := rfl
  have hInt10 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (239040688710894768037 : Int) * 13866091693750000000 = (239040688710894768037 : Int) * 13866091693750000000 := rfl
  have hBridge13 : (q11EdgeS001G010082P05U / q11EdgeS001G010082Y) = q11EdgeS001G010082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082P05LogK : Int := 1
def q11EdgeS001G010082P05LogDown : Rat := ((1287149216821 : Rat) / 1099511627776)
def q11EdgeS001G010082P05LogUp : Rat := ((643574608411 : Rat) / 549755813888)
def q11EdgeS001G010082P05LogY : Rat := ((187637589045 : Rat) / 2386660844597)
theorem q11EdgeS001G010082P05LogK_exact : logRed q11EdgeS001G010082P05LogArgument = q11EdgeS001G010082P05LogK := by
  have hBridge1 : q11EdgeS001G010082P05LogArgument = N3.frac (57332719358238376143490212634380036833369) (24487445108377076240141777418172506250000) := rfl
  have hInt2 : (24487445108377076240141777418172506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2169038491198779511966420058130795953271 : Int) * 57332719358238376143490212634380036833369 + (5078393215083689504305615454158258200886 : Int) * 24487445108377076240141777418172506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082P05LogArgument.num = (57332719358238376143490212634380036833369 : Int) ∧ q11EdgeS001G010082P05LogArgument.den = (24487445108377076240141777418172506250000 : Nat) := N3.canonical hInt2 (-2169038491198779511966420058130795953271) (5078393215083689504305615454158258200886) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57332719358238376143490212634380036833369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57332719358238376143490212634380036833369 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57332719358238376143490212634380036833369 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24487445108377076240141777418172506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24487445108377076240141777418172506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24487445108377076240141777418172506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48974890216754152480283554836345012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57332719358238376143490212634380036833369 : Int) * 1 * (48974890216754152480283554836345012500000 : Int) = (57332719358238376143490212634380036833369 : Int) * 24487445108377076240141777418172506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082P05LogArgument / pow2z (1 : Int)) = N3.frac (57332719358238376143490212634380036833369) (48974890216754152480283554836345012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (48974890216754152480283554836345012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48974890216754152480283554836345012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57332719358238376143490212634380036833369 : Int) * 3 ≤ (4 : Int) * 48974890216754152480283554836345012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23901402792301481490663581442239939499893 rfl
  have hBridge42 : (q11EdgeS001G010082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48974890216754152480283554836345012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48974890216754152480283554836345012499999 rfl
  have hInt45 : (2 : Int) * 48974890216754152480283554836345012500000 ≤ (57332719358238376143490212634380036833369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74048377641206823469903528230450085500107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G010082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G010082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57332719358238376143490212634380036833369 : Int) - (Nat.log2 24487445108377076240141777418172506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G010082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G010082P05LogDown_exact : rdn (q11EdgeS001G010082P05LogArgument / pow2z q11EdgeS001G010082P05LogK) = q11EdgeS001G010082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P05LogArgument = N3.frac (57332719358238376143490212634380036833369) (24487445108377076240141777418172506250000) := rfl
  have hInt10 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48974890216754152480283554836345012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57332719358238376143490212634380036833369 : Int) * 1 * (48974890216754152480283554836345012500000 : Int) = (57332719358238376143490212634380036833369 : Int) * 24487445108377076240141777418172506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P05LogArgument / pow2z q11EdgeS001G010082P05LogK) = N3.frac (57332719358238376143490212634380036833369) (48974890216754152480283554836345012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48974890216754152480283554836345012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287149216821 : Int) * 48974890216754152480283554836345012500000 ≤ (57332719358238376143490212634380036833369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11700731663296787944265773731930401557344 rfl
  have hInt18 : (57332719358238376143490212634380036833369 : Int) * 1099511627776 < ((1287149216821 : Int)+1) * 48974890216754152480283554836345012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37274158553457364536017781104414610942655 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082P05LogArgument / pow2z q11EdgeS001G010082P05LogK)) = N3.frac (1287149216821) 1099511627776 := root129_rdn_cert (1287149216821 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P05LogDown = N3.frac (1287149216821) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287149216821 : Int) * 1099511627776 = (1287149216821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082P05LogArgument / pow2z q11EdgeS001G010082P05LogK)) = q11EdgeS001G010082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P05LogUp_exact : rup (q11EdgeS001G010082P05LogArgument / pow2z q11EdgeS001G010082P05LogK) = q11EdgeS001G010082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P05LogArgument = N3.frac (57332719358238376143490212634380036833369) (24487445108377076240141777418172506250000) := rfl
  have hInt10 : (24487445108377076240141777418172506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48974890216754152480283554836345012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57332719358238376143490212634380036833369 : Int) * 1 * (48974890216754152480283554836345012500000 : Int) = (57332719358238376143490212634380036833369 : Int) * 24487445108377076240141777418172506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P05LogArgument / pow2z q11EdgeS001G010082P05LogK) = N3.frac (57332719358238376143490212634380036833369) (48974890216754152480283554836345012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48974890216754152480283554836345012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287149216822 : Int)-1) * 48974890216754152480283554836345012500000 < (57332719358238376143490212634380036833369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11700731663296787944265773731930401557343 rfl
  have hInt18 : (57332719358238376143490212634380036833369 : Int) * 1099511627776 ≤ (1287149216822 : Int) * 48974890216754152480283554836345012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37274158553457364536017781104414610942656 rfl
  have hBridge19 : (rup (q11EdgeS001G010082P05LogArgument / pow2z q11EdgeS001G010082P05LogK)) = N3.frac (1287149216822) 1099511627776 := root129_rup_cert (1287149216822 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P05LogUp = N3.frac (643574608411) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287149216822 : Int) * 549755813888 = (643574608411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082P05LogArgument / pow2z q11EdgeS001G010082P05LogK)) = q11EdgeS001G010082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P05LogY_exact : logCoordinate q11EdgeS001G010082P05LogDown = q11EdgeS001G010082P05LogY := by
  have hBridge1 : q11EdgeS001G010082P05LogDown = N3.frac (1287149216821) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1287149216821 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (187637589045 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082P05LogDown - (1 : Rat)) = N3.frac (187637589045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1287149216821 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2386660844597 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082P05LogDown + (1 : Rat)) = N3.frac (2386660844597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187637589045 : Int) * 1099511627776 * (2386660844597 : Int) = (187637589045 : Int) * 1099511627776 * (2386660844597 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082P05LogDown - (1 : Rat)) / (q11EdgeS001G010082P05LogDown + (1 : Rat))) = N3.frac (187637589045) (2386660844597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082P05LogDown = ((q11EdgeS001G010082P05LogDown - (1 : Rat)) / (q11EdgeS001G010082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082P05LogDown = N3.frac (187637589045) (2386660844597) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt23 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187637589045 : Int) * 2386660844597 = (187637589045 : Int) * 2386660844597 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082P05LogDown = q11EdgeS001G010082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082P05LogH0 : Rat := ((462695209402166645674157782311741765259037255640748415161903284882505583305957583279322532922904172644700779896046044197234748 : Rat) / 461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773)
def q11EdgeS001G010082P05LogH1 : Rat := ((81363786739626999806189176014933065244248946758380732502062980336440175806074213589883051827339840717 : Rat) / 243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991)
def q11EdgeS001G010082P05LogH2 : Rat := ((14294118744527886243029425681361858859368970795021729687076706146725659501408 : Rat) / 71154927172243712841374752454786587188908431370526522793927110847697019962665)
def q11EdgeS001G010082P05LogH3 : Rat := ((358631859087244997315027340528729280216740759616391 : Rat) / 2498351600045007288179243656955568889137846159592637)
def q11EdgeS001G010082P05LogH4 : Rat := ((62974520641860701961124724 : Rat) / 563918848726114073025148491)
def q11EdgeS001G010082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P05LogP1 : Rat := ((35207864822620304012025 : Rat) / 5696149987132465384092409)
def q11EdgeS001G010082P05LogP2 : Rat := ((1239593745367904251292225702036434311344600625 : Rat) / 32446124675909185560769398142280115443348651423281)
def q11EdgeS001G010082P05LogP3 : Rat := ((43643449021878786510468608603555450746368382280629137490008822515625 : Rat) / 184817992655178474912661694687757369321840081481887072192018469734277973929)
def q11EdgeS001G010082P05LogP4 : Rat := ((1536592653555228642456855832864088626039021889528740330089966172143682793802838340750390625 : Rat) / 1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961)
def q11EdgeS001G010082P05LogP5 : Rat := ((54100146433803922342771999337453239369902209004904081988028662050686794611234889852813388598296055103773447265625 : Rat) / 5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049)
def q11EdgeS001G010082P05LogP6 : Rat := ((1904750642525332406981730670551130221930378316230837076988170240699575694023569927031949414475922674310677147500671674399281953369140625 : Rat) / 34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041)
theorem q11EdgeS001G010082P05LogH6_exact : hsum (q11EdgeS001G010082P05LogY ^ 2) 6 0 = q11EdgeS001G010082P05LogH6 := by
  have hBridge1 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt2 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge6 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge8 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082P05LogH5_exact : hsum (q11EdgeS001G010082P05LogY ^ 2) 5 1 = q11EdgeS001G010082P05LogH5 := by
  have hBridge1 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt2 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge6 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge8 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35207864822620304012025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5696149987132465384092409 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH6)) = q11EdgeS001G010082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 5 0 q11EdgeS001G010082P05LogH6 q11EdgeS001G010082P05LogH5 q11EdgeS001G010082P05LogH6_exact hBridge32
theorem q11EdgeS001G010082P05LogH4_exact : hsum (q11EdgeS001G010082P05LogY ^ 2) 4 2 = q11EdgeS001G010082P05LogH4 := by
  have hBridge1 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt2 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge6 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge8 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P05LogH4 = N3.frac (62974520641860701961124724) (563918848726114073025148491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62657649858457119225016499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35207864822620304012025 : Int) * (1 : Int) * (62657649858457119225016499 : Int) = (35207864822620304012025 : Int) * 5696149987132465384092409 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH5) = N3.frac (35207864822620304012025) (62657649858457119225016499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62657649858457119225016499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563918848726114073025148491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62657649858457119225016499 + (35207864822620304012025 : Int) * 9) * (563918848726114073025148491 : Int) = (62974520641860701961124724 : Int) * 9 * 62657649858457119225016499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH5)) = N3.frac (62974520641860701961124724) (563918848726114073025148491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563918848726114073025148491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563918848726114073025148491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62974520641860701961124724 : Int) * 563918848726114073025148491 = (62974520641860701961124724 : Int) * 563918848726114073025148491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH5)) = q11EdgeS001G010082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 4 1 q11EdgeS001G010082P05LogH5 q11EdgeS001G010082P05LogH4 q11EdgeS001G010082P05LogH5_exact hBridge32
theorem q11EdgeS001G010082P05LogH3_exact : hsum (q11EdgeS001G010082P05LogY ^ 2) 3 3 = q11EdgeS001G010082P05LogH3 := by
  have hBridge1 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt2 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge6 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge8 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P05LogH3 = N3.frac (358631859087244997315027340528729280216740759616391) (2498351600045007288179243656955568889137846159592637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P05LogH4 = N3.frac (62974520641860701961124724) (563918848726114073025148491) := rfl
  have hInt19 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563918848726114073025148491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (356907371435001041168463379565081269876835165656091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35207864822620304012025 : Int) * (62974520641860701961124724 : Int) * (356907371435001041168463379565081269876835165656091 : Int) = (246355378891993735223422994806858619986513422900 : Int) * 5696149987132465384092409 * 563918848726114073025148491 := rfl
  have hBridge23 : ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH4) = N3.frac (246355378891993735223422994806858619986513422900) (356907371435001041168463379565081269876835165656091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356907371435001041168463379565081269876835165656091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2498351600045007288179243656955568889137846159592637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 356907371435001041168463379565081269876835165656091 + (246355378891993735223422994806858619986513422900 : Int) * 7) * (2498351600045007288179243656955568889137846159592637 : Int) = (358631859087244997315027340528729280216740759616391 : Int) * 7 * 356907371435001041168463379565081269876835165656091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH4)) = N3.frac (358631859087244997315027340528729280216740759616391) (2498351600045007288179243656955568889137846159592637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2498351600045007288179243656955568889137846159592637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2498351600045007288179243656955568889137846159592637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (358631859087244997315027340528729280216740759616391 : Int) * 2498351600045007288179243656955568889137846159592637 = (358631859087244997315027340528729280216740759616391 : Int) * 2498351600045007288179243656955568889137846159592637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH4)) = q11EdgeS001G010082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 3 2 q11EdgeS001G010082P05LogH4 q11EdgeS001G010082P05LogH3 q11EdgeS001G010082P05LogH4_exact hBridge32
theorem q11EdgeS001G010082P05LogH2_exact : hsum (q11EdgeS001G010082P05LogY ^ 2) 2 4 = q11EdgeS001G010082P05LogH2 := by
  have hBridge1 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt2 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge6 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge8 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P05LogH2 = N3.frac (14294118744527886243029425681361858859368970795021729687076706146725659501408) (71154927172243712841374752454786587188908431370526522793927110847697019962665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P05LogH3 = N3.frac (358631859087244997315027340528729280216740759616391) (2498351600045007288179243656955568889137846159592637) := rfl
  have hInt19 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2498351600045007288179243656955568889137846159592637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14230985434448742568274950490957317437781686274105304558785422169539403992533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35207864822620304012025 : Int) * (358631859087244997315027340528729280216740759616391 : Int) * (14230985434448742568274950490957317437781686274105304558785422169539403992533 : Int) = (12626662015828734950895038080908284317456904183285025658256795437251101775 : Int) * 5696149987132465384092409 * 2498351600045007288179243656955568889137846159592637 := rfl
  have hBridge23 : ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH3) = N3.frac (12626662015828734950895038080908284317456904183285025658256795437251101775) (14230985434448742568274950490957317437781686274105304558785422169539403992533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14230985434448742568274950490957317437781686274105304558785422169539403992533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71154927172243712841374752454786587188908431370526522793927110847697019962665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14230985434448742568274950490957317437781686274105304558785422169539403992533 + (12626662015828734950895038080908284317456904183285025658256795437251101775 : Int) * 5) * (71154927172243712841374752454786587188908431370526522793927110847697019962665 : Int) = (14294118744527886243029425681361858859368970795021729687076706146725659501408 : Int) * 5 * 14230985434448742568274950490957317437781686274105304558785422169539403992533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH3)) = N3.frac (14294118744527886243029425681361858859368970795021729687076706146725659501408) (71154927172243712841374752454786587188908431370526522793927110847697019962665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71154927172243712841374752454786587188908431370526522793927110847697019962665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71154927172243712841374752454786587188908431370526522793927110847697019962665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14294118744527886243029425681361858859368970795021729687076706146725659501408 : Int) * 71154927172243712841374752454786587188908431370526522793927110847697019962665 = (14294118744527886243029425681361858859368970795021729687076706146725659501408 : Int) * 71154927172243712841374752454786587188908431370526522793927110847697019962665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH3)) = q11EdgeS001G010082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 2 3 q11EdgeS001G010082P05LogH3 q11EdgeS001G010082P05LogH2 q11EdgeS001G010082P05LogH3_exact hBridge32
theorem q11EdgeS001G010082P05LogH1_exact : hsum (q11EdgeS001G010082P05LogY ^ 2) 1 5 = q11EdgeS001G010082P05LogH1 := by
  have hBridge1 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt2 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge6 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge8 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P05LogH1 = N3.frac (81363786739626999806189176014933065244248946758380732502062980336440175806074213589883051827339840717) (243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P05LogH2 = N3.frac (14294118744527886243029425681361858859368970795021729687076706146725659501408) (71154927172243712841374752454786587188908431370526522793927110847697019962665) := rfl
  have hInt19 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71154927172243712841374752454786587188908431370526522793927110847697019962665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81061827499317507284033436497127828727132395061007530926731479498531646458317548377337983761217981997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35207864822620304012025 : Int) * (14294118744527886243029425681361858859368970795021729687076706146725659501408 : Int) * (81061827499317507284033436497127828727132395061007530926731479498531646458317548377337983761217981997 : Int) = (100653080103164174051913172601745505705517232457733858443833612636176449252221737515022688707286240 : Int) * 5696149987132465384092409 * 71154927172243712841374752454786587188908431370526522793927110847697019962665 := rfl
  have hBridge23 : ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH2) = N3.frac (100653080103164174051913172601745505705517232457733858443833612636176449252221737515022688707286240) (81061827499317507284033436497127828727132395061007530926731479498531646458317548377337983761217981997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81061827499317507284033436497127828727132395061007530926731479498531646458317548377337983761217981997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81061827499317507284033436497127828727132395061007530926731479498531646458317548377337983761217981997 + (100653080103164174051913172601745505705517232457733858443833612636176449252221737515022688707286240 : Int) * 3) * (243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991 : Int) = (81363786739626999806189176014933065244248946758380732502062980336440175806074213589883051827339840717 : Int) * 3 * 81061827499317507284033436497127828727132395061007530926731479498531646458317548377337983761217981997 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH2)) = N3.frac (81363786739626999806189176014933065244248946758380732502062980336440175806074213589883051827339840717) (243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81363786739626999806189176014933065244248946758380732502062980336440175806074213589883051827339840717 : Int) * 243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991 = (81363786739626999806189176014933065244248946758380732502062980336440175806074213589883051827339840717 : Int) * 243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH2)) = q11EdgeS001G010082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 1 4 q11EdgeS001G010082P05LogH2 q11EdgeS001G010082P05LogH1 q11EdgeS001G010082P05LogH2_exact hBridge32
theorem q11EdgeS001G010082P05LogH0_exact : hsum (q11EdgeS001G010082P05LogY ^ 2) 0 6 = q11EdgeS001G010082P05LogH0 := by
  have hBridge1 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt2 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge6 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge8 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P05LogH0 = N3.frac (462695209402166645674157782311741765259037255640748415161903284882505583305957583279322532922904172644700779896046044197234748) (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P05LogH1 = N3.frac (81363786739626999806189176014933065244248946758380732502062980336440175806074213589883051827339840717) (243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991) := rfl
  have hInt19 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35207864822620304012025 : Int) * (81363786739626999806189176014933065244248946758380732502062980336440175806074213589883051827339840717 : Int) * (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 : Int) = (954881734995097934408621943375040352601938404022594211258026478159772591254032774643820669526834143606065822717959850873975 : Int) * 5696149987132465384092409 * 243185482497952521852100309491383486181397185183022592780194438495594939374952645132013951283653945991 := rfl
  have hBridge23 : ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH1) = N3.frac (954881734995097934408621943375040352601938404022594211258026478159772591254032774643820669526834143606065822717959850873975) (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 + (954881734995097934408621943375040352601938404022594211258026478159772591254032774643820669526834143606065822717959850873975 : Int) * 1) * (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 : Int) = (462695209402166645674157782311741765259037255640748415161903284882505583305957583279322532922904172644700779896046044197234748 : Int) * 1 * 461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH1)) = N3.frac (462695209402166645674157782311741765259037255640748415161903284882505583305957583279322532922904172644700779896046044197234748) (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (462695209402166645674157782311741765259037255640748415161903284882505583305957583279322532922904172644700779896046044197234748 : Int) * 461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 = (462695209402166645674157782311741765259037255640748415161903284882505583305957583279322532922904172644700779896046044197234748 : Int) * 461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P05LogY ^ 2) * q11EdgeS001G010082P05LogH1)) = q11EdgeS001G010082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 0 5 q11EdgeS001G010082P05LogH1 q11EdgeS001G010082P05LogH0 q11EdgeS001G010082P05LogH1_exact hBridge32
theorem q11EdgeS001G010082P05LogP0_exact : (q11EdgeS001G010082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P05LogP0 := by
  have hBridge1 : q11EdgeS001G010082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082P05LogP1_exact : (q11EdgeS001G010082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P05LogP1 := by
  have hBridge1 : q11EdgeS001G010082P05LogP1 = N3.frac (35207864822620304012025) (5696149987132465384092409) := rfl
  have hBridge2 : q11EdgeS001G010082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt4 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge8 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge10 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35207864822620304012025 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 1 * 5696149987132465384092409 := rfl
  have hBridge15 : (q11EdgeS001G010082P05LogP0 * (q11EdgeS001G010082P05LogY ^ 2)) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35207864822620304012025 : Int) * 5696149987132465384092409 = (35207864822620304012025 : Int) * 5696149987132465384092409 := rfl
  have hBridge19 : (q11EdgeS001G010082P05LogP0 * (q11EdgeS001G010082P05LogY ^ 2)) = q11EdgeS001G010082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 0 q11EdgeS001G010082P05LogP0 q11EdgeS001G010082P05LogP1 q11EdgeS001G010082P05LogP0_exact hBridge19
theorem q11EdgeS001G010082P05LogP2_exact : (q11EdgeS001G010082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P05LogP2 := by
  have hBridge1 : q11EdgeS001G010082P05LogP2 = N3.frac (1239593745367904251292225702036434311344600625) (32446124675909185560769398142280115443348651423281) := rfl
  have hBridge2 : q11EdgeS001G010082P05LogP1 = N3.frac (35207864822620304012025) (5696149987132465384092409) := rfl
  have hBridge3 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt4 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge8 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge10 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge9.trans hBridge8
  have hInt11 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32446124675909185560769398142280115443348651423281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35207864822620304012025 : Int) * (35207864822620304012025 : Int) * (32446124675909185560769398142280115443348651423281 : Int) = (1239593745367904251292225702036434311344600625 : Int) * 5696149987132465384092409 * 5696149987132465384092409 := rfl
  have hBridge15 : (q11EdgeS001G010082P05LogP1 * (q11EdgeS001G010082P05LogY ^ 2)) = N3.frac (1239593745367904251292225702036434311344600625) (32446124675909185560769398142280115443348651423281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32446124675909185560769398142280115443348651423281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32446124675909185560769398142280115443348651423281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1239593745367904251292225702036434311344600625 : Int) * 32446124675909185560769398142280115443348651423281 = (1239593745367904251292225702036434311344600625 : Int) * 32446124675909185560769398142280115443348651423281 := rfl
  have hBridge19 : (q11EdgeS001G010082P05LogP1 * (q11EdgeS001G010082P05LogY ^ 2)) = q11EdgeS001G010082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 1 q11EdgeS001G010082P05LogP1 q11EdgeS001G010082P05LogP2 q11EdgeS001G010082P05LogP1_exact hBridge19
theorem q11EdgeS001G010082P05LogP3_exact : (q11EdgeS001G010082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P05LogP3 := by
  have hBridge1 : q11EdgeS001G010082P05LogP3 = N3.frac (43643449021878786510468608603555450746368382280629137490008822515625) (184817992655178474912661694687757369321840081481887072192018469734277973929) := rfl
  have hBridge2 : q11EdgeS001G010082P05LogP2 = N3.frac (1239593745367904251292225702036434311344600625) (32446124675909185560769398142280115443348651423281) := rfl
  have hBridge3 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt4 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge8 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge10 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge9.trans hBridge8
  have hInt11 : (32446124675909185560769398142280115443348651423281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184817992655178474912661694687757369321840081481887072192018469734277973929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1239593745367904251292225702036434311344600625 : Int) * (35207864822620304012025 : Int) * (184817992655178474912661694687757369321840081481887072192018469734277973929 : Int) = (43643449021878786510468608603555450746368382280629137490008822515625 : Int) * 32446124675909185560769398142280115443348651423281 * 5696149987132465384092409 := rfl
  have hBridge15 : (q11EdgeS001G010082P05LogP2 * (q11EdgeS001G010082P05LogY ^ 2)) = N3.frac (43643449021878786510468608603555450746368382280629137490008822515625) (184817992655178474912661694687757369321840081481887072192018469734277973929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184817992655178474912661694687757369321840081481887072192018469734277973929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184817992655178474912661694687757369321840081481887072192018469734277973929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43643449021878786510468608603555450746368382280629137490008822515625 : Int) * 184817992655178474912661694687757369321840081481887072192018469734277973929 = (43643449021878786510468608603555450746368382280629137490008822515625 : Int) * 184817992655178474912661694687757369321840081481887072192018469734277973929 := rfl
  have hBridge19 : (q11EdgeS001G010082P05LogP2 * (q11EdgeS001G010082P05LogY ^ 2)) = q11EdgeS001G010082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 2 q11EdgeS001G010082P05LogP2 q11EdgeS001G010082P05LogP3 q11EdgeS001G010082P05LogP2_exact hBridge19
theorem q11EdgeS001G010082P05LogP4_exact : (q11EdgeS001G010082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P05LogP4 := by
  have hBridge1 : q11EdgeS001G010082P05LogP4 = N3.frac (1536592653555228642456855832864088626039021889528740330089966172143682793802838340750390625) (1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961) := rfl
  have hBridge2 : q11EdgeS001G010082P05LogP3 = N3.frac (43643449021878786510468608603555450746368382280629137490008822515625) (184817992655178474912661694687757369321840081481887072192018469734277973929) := rfl
  have hBridge3 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt4 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge8 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge10 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge9.trans hBridge8
  have hInt11 : (184817992655178474912661694687757369321840081481887072192018469734277973929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43643449021878786510468608603555450746368382280629137490008822515625 : Int) * (35207864822620304012025 : Int) * (1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961 : Int) = (1536592653555228642456855832864088626039021889528740330089966172143682793802838340750390625 : Int) * 184817992655178474912661694687757369321840081481887072192018469734277973929 * 5696149987132465384092409 := rfl
  have hBridge15 : (q11EdgeS001G010082P05LogP3 * (q11EdgeS001G010082P05LogY ^ 2)) = N3.frac (1536592653555228642456855832864088626039021889528740330089966172143682793802838340750390625) (1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1536592653555228642456855832864088626039021889528740330089966172143682793802838340750390625 : Int) * 1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961 = (1536592653555228642456855832864088626039021889528740330089966172143682793802838340750390625 : Int) * 1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961 := rfl
  have hBridge19 : (q11EdgeS001G010082P05LogP3 * (q11EdgeS001G010082P05LogY ^ 2)) = q11EdgeS001G010082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 3 q11EdgeS001G010082P05LogP3 q11EdgeS001G010082P05LogP4 q11EdgeS001G010082P05LogP3_exact hBridge19
theorem q11EdgeS001G010082P05LogP5_exact : (q11EdgeS001G010082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P05LogP5 := by
  have hBridge1 : q11EdgeS001G010082P05LogP5 = N3.frac (54100146433803922342771999337453239369902209004904081988028662050686794611234889852813388598296055103773447265625) (5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049) := rfl
  have hBridge2 : q11EdgeS001G010082P05LogP4 = N3.frac (1536592653555228642456855832864088626039021889528740330089966172143682793802838340750390625) (1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961) := rfl
  have hBridge3 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt4 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge8 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge10 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge9.trans hBridge8
  have hInt11 : (1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1536592653555228642456855832864088626039021889528740330089966172143682793802838340750390625 : Int) * (35207864822620304012025 : Int) * (5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049 : Int) = (54100146433803922342771999337453239369902209004904081988028662050686794611234889852813388598296055103773447265625 : Int) * 1052751006484642951740693980482179593858862273519578323723785448032878525432695433471921867028804961 * 5696149987132465384092409 := rfl
  have hBridge15 : (q11EdgeS001G010082P05LogP4 * (q11EdgeS001G010082P05LogY ^ 2)) = N3.frac (54100146433803922342771999337453239369902209004904081988028662050686794611234889852813388598296055103773447265625) (5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54100146433803922342771999337453239369902209004904081988028662050686794611234889852813388598296055103773447265625 : Int) * 5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049 = (54100146433803922342771999337453239369902209004904081988028662050686794611234889852813388598296055103773447265625 : Int) * 5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049 := rfl
  have hBridge19 : (q11EdgeS001G010082P05LogP4 * (q11EdgeS001G010082P05LogY ^ 2)) = q11EdgeS001G010082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 4 q11EdgeS001G010082P05LogP4 q11EdgeS001G010082P05LogP5 q11EdgeS001G010082P05LogP4_exact hBridge19
theorem q11EdgeS001G010082P05LogP6_exact : (q11EdgeS001G010082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P05LogP6 := by
  have hBridge1 : q11EdgeS001G010082P05LogP6 = N3.frac (1904750642525332406981730670551130221930378316230837076988170240699575694023569927031949414475922674310677147500671674399281953369140625) (34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041) := rfl
  have hBridge2 : q11EdgeS001G010082P05LogP5 = N3.frac (54100146433803922342771999337453239369902209004904081988028662050686794611234889852813388598296055103773447265625) (5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049) := rfl
  have hBridge3 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hInt4 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge8 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge10 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge9.trans hBridge8
  have hInt11 : (5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54100146433803922342771999337453239369902209004904081988028662050686794611234889852813388598296055103773447265625 : Int) * (35207864822620304012025 : Int) * (34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041 : Int) = (1904750642525332406981730670551130221930378316230837076988170240699575694023569927031949414475922674310677147500671674399281953369140625 : Int) * 5996627632041188931685054030758009414369289834243192479878509849407088450840305850710113146147757642871359923030234861641049 * 5696149987132465384092409 := rfl
  have hBridge15 : (q11EdgeS001G010082P05LogP5 * (q11EdgeS001G010082P05LogY ^ 2)) = N3.frac (1904750642525332406981730670551130221930378316230837076988170240699575694023569927031949414475922674310677147500671674399281953369140625) (34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1904750642525332406981730670551130221930378316230837076988170240699575694023569927031949414475922674310677147500671674399281953369140625 : Int) * 34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041 = (1904750642525332406981730670551130221930378316230837076988170240699575694023569927031949414475922674310677147500671674399281953369140625 : Int) * 34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041 := rfl
  have hBridge19 : (q11EdgeS001G010082P05LogP5 * (q11EdgeS001G010082P05LogY ^ 2)) = q11EdgeS001G010082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05LogY ^ 2) 5 q11EdgeS001G010082P05LogP5 q11EdgeS001G010082P05LogP6 q11EdgeS001G010082P05LogP5_exact hBridge19
def q11EdgeS001G010082P05LogPositive : QI := ⟨((467683283867 : Rat) / 549755813888), ((116920820967 : Rat) / 137438953472)⟩
theorem q11EdgeS001G010082P05LogPositive_exact : logPos q11EdgeS001G010082P05LogArgument q11EdgeS001G010082P05LogK = q11EdgeS001G010082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082P05LogArgument q11EdgeS001G010082P05LogK q11EdgeS001G010082P05LogDown q11EdgeS001G010082P05LogUp q11EdgeS001G010082P05LogY q11EdgeS001G010082P05LogH0 q11EdgeS001G010082P05LogP6 q11EdgeS001G010082P05LogPositive
    q11EdgeS001G010082P05LogDown_exact q11EdgeS001G010082P05LogUp_exact q11EdgeS001G010082P05LogY_exact q11EdgeS001G010082P05LogH0_exact q11EdgeS001G010082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P05LogDown = N3.frac (1287149216821) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082P05LogUp = N3.frac (643574608411) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082P05LogY = N3.frac (187637589045) (2386660844597) := rfl
  have hBridge7 : q11EdgeS001G010082P05LogH0 = N3.frac (462695209402166645674157782311741765259037255640748415161903284882505583305957583279322532922904172644700779896046044197234748) (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773) := rfl
  have hBridge8 : q11EdgeS001G010082P05LogP6 = N3.frac (1904750642525332406981730670551130221930378316230837076988170240699575694023569927031949414475922674310677147500671674399281953369140625) (34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1287149216821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287149216820 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2386660844597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2386660844596 rfl
  have hInt15 : (0 : Int) * 2386660844597 ≤ (187637589045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187637589045 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G010082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187637589045 : Int) * (462695209402166645674157782311741765259037255640748415161903284882505583305957583279322532922904172644700779896046044197234748 : Int) * (1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481 : Int) = (86819013554893965193613744933899171427838090546263359280384255708819143750281281511566884878596375814622095735125285461478640570618135660 : Int) * 2386660844597 * 461740327667171547739749160368366724906435317236725820950645258404345810714703550504678712253377338501094714073328084346360773 := rfl
  have hBridge21 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0) = N3.frac (86819013554893965193613744933899171427838090546263359280384255708819143750281281511566884878596375814622095735125285461478640570618135660) (1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (86819013554893965193613744933899171427838090546263359280384255708819143750281281511566884878596375814622095735125285461478640570618135660 : Int) * (1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481 : Int) = (173638027109787930387227489867798342855676181092526718560768511417638287500562563023133769757192751629244191470250570922957281141236271320 : Int) * 1 * 1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0)) = N3.frac (173638027109787930387227489867798342855676181092526718560768511417638287500562563023133769757192751629244191470250570922957281141236271320) (1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81522822241240642397292915853803550933259208173809293549851144416526261822201860244416268833187794369024906782962479681585755617238950899844252007908283969737477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187637589045 : Int) * (1904750642525332406981730670551130221930378316230837076988170240699575694023569927031949414475922674310677147500671674399281953369140625 : Int) * (81522822241240642397292915853803550933259208173809293549851144416526261822201860244416268833187794369024906782962479681585755617238950899844252007908283969737477 : Int) = (357402818295368023183258668383745256242851973102300860808255313950885717381065276512241560818661552809504217258403880502404514409363661778564453125 : Int) * 2386660844597 * 34157690409089604699219853563898037603038699588601952986771244185805157091384443671234820812043542431467029150865250998570118063701132399277203697041 := rfl
  have hBridge31 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) = N3.frac (357402818295368023183258668383745256242851973102300860808255313950885717381065276512241560818661552809504217258403880502404514409363661778564453125) (81522822241240642397292915853803550933259208173809293549851144416526261822201860244416268833187794369024906782962479681585755617238950899844252007908283969737477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2386660844597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (187637589045 : Int) * (187637589045 : Int) * (5696149987132465384092409 : Int) = (35207864822620304012025 : Int) * 2386660844597 * 2386660844597 := rfl
  have hBridge36 : (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) = N3.frac (35207864822620304012025) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G010082P05LogY ^ 2) = (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogY) := pow_two q11EdgeS001G010082P05LogY
  have hBridge38 : (q11EdgeS001G010082P05LogY ^ 2) = N3.frac (35207864822620304012025) (5696149987132465384092409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5696149987132465384092409 - (35207864822620304012025 : Int) * 1) * (5696149987132465384092409 : Int) = (5660942122309845080080384 : Int) * 1 * 5696149987132465384092409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2)) = N3.frac (5660942122309845080080384) (5696149987132465384092409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81522822241240642397292915853803550933259208173809293549851144416526261822201860244416268833187794369024906782962479681585755617238950899844252007908283969737477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5696149987132465384092409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81018930224367499570190604516483548985176786281120736950531278364316010693845989768049256605727102601314876863864371889617482045284006549218216313874983684145152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5660942122309845080080384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (357402818295368023183258668383745256242851973102300860808255313950885717381065276512241560818661552809504217258403880502404514409363661778564453125 : Int) * 5696149987132465384092409 * (81018930224367499570190604516483548985176786281120736950531278364316010693845989768049256605727102601314876863864371889617482045284006549218216313874983684145152 : Int) = (357402818295368023183258668383745256242851973102300860808255313950885717381065276512241560818661552809504217258403880502404514409363661778564453125 : Int) * 81522822241240642397292915853803550933259208173809293549851144416526261822201860244416268833187794369024906782962479681585755617238950899844252007908283969737477 * (5660942122309845080080384 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2))) = N3.frac (357402818295368023183258668383745256242851973102300860808255313950885717381065276512241560818661552809504217258403880502404514409363661778564453125) (81018930224367499570190604516483548985176786281120736950531278364316010693845989768049256605727102601314876863864371889617482045284006549218216313874983684145152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81018930224367499570190604516483548985176786281120736950531278364316010693845989768049256605727102601314876863864371889617482045284006549218216313874983684145152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40509465112183749785095302258241774492588393140560368475265639182158005346922994884024628302863551300657438431932185944808741022642003274609108156937491842072576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (357402818295368023183258668383745256242851973102300860808255313950885717381065276512241560818661552809504217258403880502404514409363661778564453125 : Int) * (40509465112183749785095302258241774492588393140560368475265639182158005346922994884024628302863551300657438431932185944808741022642003274609108156937491842072576 : Int) = (357402818295368023183258668383745256242851973102300860808255313950885717381065276512241560818661552809504217258403880502404514409363661778564453125 : Int) * 1 * 81018930224367499570190604516483548985176786281120736950531278364316010693845989768049256605727102601314876863864371889617482045284006549218216313874983684145152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2)))) = N3.frac (357402818295368023183258668383745256242851973102300860808255313950885717381065276512241560818661552809504217258403880502404514409363661778564453125) (40509465112183749785095302258241774492588393140560368475265639182158005346922994884024628302863551300657438431932185944808741022642003274609108156937491842072576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G010082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G010082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G010082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G010082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((643574608411 : Int) * 1099511627776 - (1287149216821 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G010082P05LogUp - q11EdgeS001G010082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287149216821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1287149216821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1287149216821 : Int) = (1 : Int) * 1099511627776 * (1287149216821 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G010082P05LogUp - q11EdgeS001G010082P05LogDown) / q11EdgeS001G010082P05LogDown) = N3.frac (1) (1287149216821) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40509465112183749785095302258241774492588393140560368475265639182158005346922994884024628302863551300657438431932185944808741022642003274609108156937491842072576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((173638027109787930387227489867798342855676181092526718560768511417638287500562563023133769757192751629244191470250570922957281141236271320 : Int) * 40509465112183749785095302258241774492588393140560368475265639182158005346922994884024628302863551300657438431932185944808741022642003274609108156937491842072576 - (357402818295368023183258668383745256242851973102300860808255313950885717381065276512241560818661552809504217258403880502404514409363661778564453125 : Int) * 1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481) * (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 : Int) = (491477410850261130998537255379217877105549012540420299042027515649161258090000069968465588546956210388938525145393691087729883138118631839624670454695171554002815 : Int) * 1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481 * 40509465112183749785095302258241774492588393140560368475265639182158005346922994884024628302863551300657438431932185944808741022642003274609108156937491842072576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2))))) = N3.frac (491477410850261130998537255379217877105549012540420299042027515649161258090000069968465588546956210388938525145393691087729883138118631839624670454695171554002815) (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G010082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((491477410850261130998537255379217877105549012540420299042027515649161258090000069968465588546956210388938525145393691087729883138118631839624670454695171554002815 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352) * (1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000 : Int) = (1265316995880549912074390514543744925057176440702824636431850152585991910696033549641949215080329135902907834588597821459710371371360692235757487740028798311075755751950733065867 : Int) * 3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2))))) + ((q11EdgeS001G010082P05LogK : Rat) * L2.lo)) = N3.frac (1265316995880549912074390514543744925057176440702824636431850152585991910696033549641949215080329135902907834588597821459710371371360692235757487740028798311075755751950733065867) (1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40509465112183749785095302258241774492588393140560368475265639182158005346922994884024628302863551300657438431932185944808741022642003274609108156937491842072576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((173638027109787930387227489867798342855676181092526718560768511417638287500562563023133769757192751629244191470250570922957281141236271320 : Int) * 40509465112183749785095302258241774492588393140560368475265639182158005346922994884024628302863551300657438431932185944808741022642003274609108156937491842072576 + (357402818295368023183258668383745256242851973102300860808255313950885717381065276512241560818661552809504217258403880502404514409363661778564453125 : Int) * 1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481) * (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 : Int) = (491477410850316171032554742054788098940480109309881698245885269981725729408348506368942272599539095589304599024526354737187677335716002134843712458609070479784065 : Int) * 1102017560414627172838637437433687727306623670036753680016985209875449285135613068053971140986771891772762676299341427976765457171449793481 * 40509465112183749785095302258241774492588393140560368475265639182158005346922994884024628302863551300657438431932185944808741022642003274609108156937491842072576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2))))) = N3.frac (491477410850316171032554742054788098940480109309881698245885269981725729408348506368942272599539095589304599024526354737187677335716002134843712458609070479784065) (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287149216821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((491477410850316171032554742054788098940480109309881698245885269981725729408348506368942272599539095589304599024526354737187677335716002134843712458609070479784065 : Int) * 1287149216821 + (1 : Int) * 3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352) * (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 : Int) = (491477410852739533275933188343364041227317324008100457837302794294650196711225050836379859570266534136999186131739701122224531474339053443087611608897377166440577 : Int) * 3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 * 1287149216821 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2))))) + ((q11EdgeS001G010082P05LogUp - q11EdgeS001G010082P05LogDown) / q11EdgeS001G010082P05LogDown)) = N3.frac (491477410852739533275933188343364041227317324008100457837302794294650196711225050836379859570266534136999186131739701122224531474339053443087611608897377166440577) (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G010082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((491477410852739533275933188343364041227317324008100457837302794294650196711225050836379859570266534136999186131739701122224531474339053443087611608897377166440577 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352) * (1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000 : Int) = (1265316995881731706374715508525003466572155159337222512900129316383996102568544667140795477742751027284233822101980973222026727598987111265571833201371438169599440886878571807093 : Int) * 3119228813638148733452338273884616635929306271823148372595454217026166411713070606069896379320493450150622759258778317750273058743434252144901328084186871839588352 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2))))) + ((q11EdgeS001G010082P05LogUp - q11EdgeS001G010082P05LogDown) / q11EdgeS001G010082P05LogDown)) + ((q11EdgeS001G010082P05LogK : Rat) * L2.hi)) = N3.frac (1265316995881731706374715508525003466572155159337222512900129316383996102568544667140795477742751027284233822101980973222026727598987111265571833201371438169599440886878571807093) (1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935366567734 : Int) * 1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000 ≤ (1265316995880549912074390514543744925057176440702824636431850152585991910696033549641949215080329135902907834588597821459710371371360692235757487740028798311075755751950733065867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346418838342479143552864682623328233063300189967554630077521989314712372974094127438988952602685937297866919732922601521424153464425081185918426592562552092745400607892194721792 rfl
  have hInt114 : (1265316995880549912074390514543744925057176440702824636431850152585991910696033549641949215080329135902907834588597821459710371371360692235757487740028798311075755751950733065867 : Int) * 1099511627776 < ((935366567734 : Int)+1) * 1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1140945364938040691658096789832944195415563655773311254987296496434611668255664424191935453124935832679045940783996686041076351383785373823971809348459782883254599392107805278207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2))))) + ((q11EdgeS001G010082P05LogK : Rat) * L2.lo))) = N3.frac (935366567734) 1099511627776 := root129_rdn_cert (935366567734 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935366567736 : Int)-1) * 1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000 < (1265316995881731706374715508525003466572155159337222512900129316383996102568544667140795477742751027284233822101980973222026727598987111265571833201371438169599440886878571807093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158451209908692446492885028404979816289949325502078162140422969381516601557587637741609926013465827451513838173703206065522416909248279452871823973855608071347567270926292615167 rfl
  have hInt118 : (1265316995881731706374715508525003466572155159337222512900129316383996102568544667140795477742751027284233822101980973222026727598987111265571833201371438169599440886878571807093 : Int) * 1099511627776 ≤ (935366567736 : Int) * 1487364203280519835210961472456272428478863845740865885064818485749324041229758551630924405727621769976912860516919287562500504848210455009890235941022334976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1328912993371827388718076444051292612188914520238787722924395516367807439672170913889314479714155942525399022343216081496978087938962175557018411967166726904652432729073707384832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2))))) + ((q11EdgeS001G010082P05LogUp - q11EdgeS001G010082P05LogDown) / q11EdgeS001G010082P05LogDown)) + ((q11EdgeS001G010082P05LogK : Rat) * L2.hi))) = N3.frac (935366567736) 1099511627776 := root129_rup_cert (935366567736 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G010082P05LogPositive.lo = N3.frac (467683283867) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G010082P05LogPositive.hi = N3.frac (116920820967) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935366567734 : Int) * 549755813888 = (467683283867 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2))))) + ((q11EdgeS001G010082P05LogK : Rat) * L2.lo))) = q11EdgeS001G010082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935366567736 : Int) * 137438953472 = (116920820967 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082P05LogY * q11EdgeS001G010082P05LogP6) / ((1 : Rat) - (q11EdgeS001G010082P05LogY ^ 2))))) + ((q11EdgeS001G010082P05LogUp - q11EdgeS001G010082P05LogDown) / q11EdgeS001G010082P05LogDown)) + ((q11EdgeS001G010082P05LogK : Rat) * L2.hi))) = q11EdgeS001G010082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G010082P05LogValue : QI := ⟨((467683283867 : Rat) / 549755813888), ((116920820967 : Rat) / 137438953472)⟩
theorem q11EdgeS001G010082P05LogValue_exact : logI q11EdgeS001G010082P05LogArgument = q11EdgeS001G010082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082P05LogArgument q11EdgeS001G010082P05LogK q11EdgeS001G010082P05LogPositive q11EdgeS001G010082P05LogValue q11EdgeS001G010082P05LogK_exact q11EdgeS001G010082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P05LogArgument = N3.frac (57332719358238376143490212634380036833369) (24487445108377076240141777418172506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24487445108377076240141777418172506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24487445108377076240141777418172506249999 rfl
  have hInt7 : (0 : Int) * 24487445108377076240141777418172506250000 < (57332719358238376143490212634380036833369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57332719358238376143490212634380036833368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P05LogPositive.lo = N3.frac (467683283867) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G010082P05LogPositive.hi = N3.frac (116920820967) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G010082P05LogValue.lo = N3.frac (467683283867) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G010082P05LogValue.hi = N3.frac (116920820967) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (467683283867 : Int) * 549755813888 = (467683283867 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G010082P05LogPositive.lo = q11EdgeS001G010082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116920820967 : Int) * 137438953472 = (116920820967 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G010082P05LogPositive.hi = q11EdgeS001G010082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082P05AtanMagnitude : Rat := ((239040688710894768037 : Rat) / 13866091693750000000)
def q11EdgeS001G010082P05AtanReduced : Rat := ((13866091693750000000 : Rat) / 239040688710894768037)
def q11EdgeS001G010082P05AtanRatio : Rat := ((13866091693750000000 : Rat) / 239040688710894768037)
def q11EdgeS001G010082P05AtanDown : Rat := ((31889819953 : Rat) / 549755813888)
def q11EdgeS001G010082P05AtanUp : Rat := ((63779639907 : Rat) / 1099511627776)
def q11EdgeS001G010082P05AtanIndex : Nat := 0
theorem q11EdgeS001G010082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082P05AtanArgument = q11EdgeS001G010082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082P05AtanArgument = N3.frac (239040688710894768037) (13866091693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13866091693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13866091693749999999 rfl
  have hInt5 : (0 : Int) * 13866091693750000000 ≤ (239040688710894768037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239040688710894768037 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082P05AtanMagnitude = N3.frac (239040688710894768037) (13866091693750000000) := rfl
  have hInt8 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239040688710894768037 : Int) * 13866091693750000000 = (239040688710894768037 : Int) * 13866091693750000000 := rfl
  have hBridge11 : q11EdgeS001G010082P05AtanArgument = q11EdgeS001G010082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082P05AtanMagnitude = q11EdgeS001G010082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G010082P05AtanMagnitude = N3.frac (239040688710894768037) (13866091693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13866091693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13866091693749999999 rfl
  have hInt5 : (1 : Int) * 13866091693750000000 < (239040688710894768037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225174597017144768036 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13866091693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13866091693750000000 * (239040688710894768037 : Int) = (13866091693750000000 : Int) * 1 * (239040688710894768037 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082P05AtanMagnitude) = N3.frac (13866091693750000000) (239040688710894768037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082P05AtanReduced = N3.frac (13866091693750000000) (239040688710894768037) := rfl
  have hInt14 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13866091693750000000 : Int) * 239040688710894768037 = (13866091693750000000 : Int) * 239040688710894768037 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082P05AtanMagnitude) = q11EdgeS001G010082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082P05AtanIndex_exact : atIdx q11EdgeS001G010082P05AtanReduced = q11EdgeS001G010082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G010082P05AtanReduced = N3.frac (13866091693750000000) (239040688710894768037) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (239040688710894768037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239040688710894768036 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13866091693750000000 : Int) * 8 < (1 : Int) * 239040688710894768037 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128111955160894768036 rfl
  have hBridge13 : q11EdgeS001G010082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082P05AtanIndex]
theorem q11EdgeS001G010082P05AtanRatio_exact : (q11EdgeS001G010082P05AtanReduced - (q11EdgeS001G010082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082P05AtanReduced * ((q11EdgeS001G010082P05AtanIndex : Rat) / 4)) = q11EdgeS001G010082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G010082P05AtanReduced = N3.frac (13866091693750000000) (239040688710894768037) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13866091693750000000 : Int) * 1 - (0 : Int) * 239040688710894768037) * (239040688710894768037 : Int) = (13866091693750000000 : Int) * 239040688710894768037 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082P05AtanReduced - ((q11EdgeS001G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (13866091693750000000) (239040688710894768037) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13866091693750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 239040688710894768037 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082P05AtanReduced * ((q11EdgeS001G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082P05AtanReduced * ((q11EdgeS001G010082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13866091693750000000 : Int) * 1 * (239040688710894768037 : Int) = (13866091693750000000 : Int) * 239040688710894768037 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P05AtanReduced - ((q11EdgeS001G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P05AtanReduced * ((q11EdgeS001G010082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13866091693750000000) (239040688710894768037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082P05AtanRatio = N3.frac (13866091693750000000) (239040688710894768037) := rfl
  have hInt35 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (239040688710894768037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13866091693750000000 : Int) * 239040688710894768037 = (13866091693750000000 : Int) * 239040688710894768037 := rfl
  have hBridge38 : ((q11EdgeS001G010082P05AtanReduced - ((q11EdgeS001G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P05AtanReduced * ((q11EdgeS001G010082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082P05AtanDown_exact : rdn q11EdgeS001G010082P05AtanRatio = q11EdgeS001G010082P05AtanDown := by
  have hBridge1 : q11EdgeS001G010082P05AtanRatio = N3.frac (13866091693750000000) (239040688710894768037) := rfl
  have hInt2 : 0 < (239040688710894768037 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63779639906 : Int) * 239040688710894768037 ≤ (13866091693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223227741140741515478 rfl
  have hInt4 : (13866091693750000000 : Int) * 1099511627776 < ((63779639906 : Int)+1) * 239040688710894768037 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15812947570153252558 rfl
  have hBridge5 : (rdn q11EdgeS001G010082P05AtanRatio) = N3.frac (63779639906) 1099511627776 := root129_rdn_cert (63779639906 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63779639906 : Int) * 549755813888 = (31889819953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082P05AtanRatio) = q11EdgeS001G010082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082P05AtanUp_exact : rup q11EdgeS001G010082P05AtanRatio = q11EdgeS001G010082P05AtanUp := by
  have hBridge1 : q11EdgeS001G010082P05AtanRatio = N3.frac (13866091693750000000) (239040688710894768037) := rfl
  have hInt2 : 0 < (239040688710894768037 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63779639907 : Int)-1) * 239040688710894768037 < (13866091693750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223227741140741515477 rfl
  have hInt4 : (13866091693750000000 : Int) * 1099511627776 ≤ (63779639907 : Int) * 239040688710894768037 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15812947570153252559 rfl
  have hBridge5 : (rup q11EdgeS001G010082P05AtanRatio) = N3.frac (63779639907) 1099511627776 := root129_rup_cert (63779639907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P05AtanUp = N3.frac (63779639907) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63779639907 : Int) * 1099511627776 = (63779639907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082P05AtanRatio) = q11EdgeS001G010082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082P05AtanH0 : Rat := ((8728008211034435983800931908399402375450314327964363921437844871382032402514745798242811280983017562416441640619846368037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G010082P05AtanH1 : Rat := ((9617563274347009177485398685980690599544571362518055066138914985793058403798518615419295361762747 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G010082P05AtanH2 : Rat := ((19085778796933792088131530679904785337975185660430201529809407610988129637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G010082P05AtanH3 : Rat := ((9019440009666012618661923369479476843326131950975 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G010082P05AtanH4 : Rat := ((3315393358390517418142103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G010082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P05AtanP1 : Rat := ((1016960616634756922209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G010082P05AtanP2 : Rat := ((1034208895786145037642773791780242477439681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G010082P05AtanP3 : Rat := ((1051749716387829117356920276796496666966459430478833030006775329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G010082P05AtanP4 : Rat := ((1069588040123197406998556996074367532906486016316119881881443784002553114252993381761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G010082P05AtanP5 : Rat := ((1087728912828847963291012421089431943407410320012224917738317922164745241206157735160867733947858916430049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G010082P05AtanP6 : Rat := ((1106177465921878984223754567780561359259994441137846622767852768966332267518120465296960916639429259832274342628679645083058241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G010082P05AtanH6_exact : hsum (-q11EdgeS001G010082P05AtanDown ^ 2) 6 0 = q11EdgeS001G010082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge8 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (-1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082P05AtanH5_exact : hsum (-q11EdgeS001G010082P05AtanDown ^ 2) 5 1 = q11EdgeS001G010082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge8 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (-1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1016960616634756922209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH6)) = q11EdgeS001G010082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P05AtanDown ^ 2) 5 0 q11EdgeS001G010082P05AtanH6 q11EdgeS001G010082P05AtanH5 q11EdgeS001G010082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a498166b1a8ebe84 : q11EdgeS001G010082P05AtanH4 = N3.frac (3315393358390517418142103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanH4_exact : hsum (-q11EdgeS001G010082P05AtanDown ^ 2) 4 2 = q11EdgeS001G010082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge8 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (-1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P05AtanH4 = N3.frac (3315393358390517418142103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a498166b1a8ebe84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1016960616634756922209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1016960616634756922209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH5) = N3.frac (-1016960616634756922209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1016960616634756922209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315393358390517418142103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH5)) = N3.frac (3315393358390517418142103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315393358390517418142103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315393358390517418142103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH5)) = q11EdgeS001G010082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P05AtanDown ^ 2) 4 1 q11EdgeS001G010082P05AtanH5 q11EdgeS001G010082P05AtanH4 q11EdgeS001G010082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_663c342322b5715f : q11EdgeS001G010082P05AtanH3 = N3.frac (9019440009666012618661923369479476843326131950975) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanH3_exact : hsum (-q11EdgeS001G010082P05AtanDown ^ 2) 3 3 = q11EdgeS001G010082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge8 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (-1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P05AtanH3 = N3.frac (9019440009666012618661923369479476843326131950975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_663c342322b5715f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P05AtanH4 = N3.frac (3315393358390517418142103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a498166b1a8ebe84
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1016960616634756922209 : Int) * (3315393358390517418142103 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3371624474135598246196647564646334399278665527 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH4) = N3.frac (-3371624474135598246196647564646334399278665527) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3371624474135598246196647564646334399278665527 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9019440009666012618661923369479476843326131950975 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH4)) = N3.frac (9019440009666012618661923369479476843326131950975) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9019440009666012618661923369479476843326131950975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9019440009666012618661923369479476843326131950975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH4)) = q11EdgeS001G010082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P05AtanDown ^ 2) 3 2 q11EdgeS001G010082P05AtanH4 q11EdgeS001G010082P05AtanH3 q11EdgeS001G010082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2e30a3b282a678e : q11EdgeS001G010082P05AtanH2 = N3.frac (19085778796933792088131530679904785337975185660430201529809407610988129637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanH2_exact : hsum (-q11EdgeS001G010082P05AtanDown ^ 2) 2 4 = q11EdgeS001G010082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge8 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (-1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P05AtanH2 = N3.frac (19085778796933792088131530679904785337975185660430201529809407610988129637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2e30a3b282a678e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P05AtanH3 = N3.frac (9019440009666012618661923369479476843326131950975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_663c342322b5715f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1016960616634756922209 : Int) * (9019440009666012618661923369479476843326131950975 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-9172415273930146127522514065425843243857682085222000220221907476703775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH3) = N3.frac (-9172415273930146127522514065425843243857682085222000220221907476703775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-9172415273930146127522514065425843243857682085222000220221907476703775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19085778796933792088131530679904785337975185660430201529809407610988129637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH3)) = N3.frac (19085778796933792088131530679904785337975185660430201529809407610988129637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19085778796933792088131530679904785337975185660430201529809407610988129637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19085778796933792088131530679904785337975185660430201529809407610988129637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH3)) = q11EdgeS001G010082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P05AtanDown ^ 2) 2 3 q11EdgeS001G010082P05AtanH3 q11EdgeS001G010082P05AtanH2 q11EdgeS001G010082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e4049de2e464fbc : q11EdgeS001G010082P05AtanH1 = N3.frac (9617563274347009177485398685980690599544571362518055066138914985793058403798518615419295361762747) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanH1_exact : hsum (-q11EdgeS001G010082P05AtanDown ^ 2) 1 5 = q11EdgeS001G010082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge8 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (-1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P05AtanH1 = N3.frac (9617563274347009177485398685980690599544571362518055066138914985793058403798518615419295361762747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e4049de2e464fbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P05AtanH2 = N3.frac (19085778796933792088131530679904785337975185660430201529809407610988129637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2e30a3b282a678e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1016960616634756922209 : Int) * (19085778796933792088131530679904785337975185660430201529809407610988129637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-19409485374284358320265652401468355010599431708249423270589143248596999625855741129615616408133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH2) = N3.frac (-19409485374284358320265652401468355010599431708249423270589143248596999625855741129615616408133) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-19409485374284358320265652401468355010599431708249423270589143248596999625855741129615616408133 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9617563274347009177485398685980690599544571362518055066138914985793058403798518615419295361762747 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH2)) = N3.frac (9617563274347009177485398685980690599544571362518055066138914985793058403798518615419295361762747) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9617563274347009177485398685980690599544571362518055066138914985793058403798518615419295361762747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9617563274347009177485398685980690599544571362518055066138914985793058403798518615419295361762747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH2)) = q11EdgeS001G010082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P05AtanDown ^ 2) 1 4 q11EdgeS001G010082P05AtanH2 q11EdgeS001G010082P05AtanH1 q11EdgeS001G010082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a5bae6fa904be56e : q11EdgeS001G010082P05AtanH0 = N3.frac (8728008211034435983800931908399402375450314327964363921437844871382032402514745798242811280983017562416441640619846368037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanH0_exact : hsum (-q11EdgeS001G010082P05AtanDown ^ 2) 0 6 = q11EdgeS001G010082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge8 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (-1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P05AtanH0 = N3.frac (8728008211034435983800931908399402375450314327964363921437844871382032402514745798242811280983017562416441640619846368037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a5bae6fa904be56e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P05AtanH1 = N3.frac (9617563274347009177485398685980690599544571362518055066138914985793058403798518615419295361762747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2e4049de2e464fbc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1016960616634756922209 : Int) * (9617563274347009177485398685980690599544571362518055066138914985793058403798518615419295361762747 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-9780683078003726314068024208445421964168652654053531646368673943498857532475626944416403700261330088836182510593148123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH1) = N3.frac (-9780683078003726314068024208445421964168652654053531646368673943498857532475626944416403700261330088836182510593148123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-9780683078003726314068024208445421964168652654053531646368673943498857532475626944416403700261330088836182510593148123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728008211034435983800931908399402375450314327964363921437844871382032402514745798242811280983017562416441640619846368037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH1)) = N3.frac (8728008211034435983800931908399402375450314327964363921437844871382032402514745798242811280983017562416441640619846368037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8728008211034435983800931908399402375450314327964363921437844871382032402514745798242811280983017562416441640619846368037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728008211034435983800931908399402375450314327964363921437844871382032402514745798242811280983017562416441640619846368037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P05AtanDown ^ 2)) * q11EdgeS001G010082P05AtanH1)) = q11EdgeS001G010082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P05AtanDown ^ 2) 0 5 q11EdgeS001G010082P05AtanH1 q11EdgeS001G010082P05AtanH0 q11EdgeS001G010082P05AtanH1_exact hBridge33
theorem q11EdgeS001G010082P05AtanP0_exact : (q11EdgeS001G010082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G010082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58d4c254c8ba7a95 : q11EdgeS001G010082P05AtanP1 = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanP1_exact : (q11EdgeS001G010082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G010082P05AtanP1 = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58d4c254c8ba7a95
  have hBridge2 : q11EdgeS001G010082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge10 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1016960616634756922209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P05AtanP0 * (q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1016960616634756922209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1016960616634756922209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P05AtanP0 * (q11EdgeS001G010082P05AtanDown ^ 2)) = q11EdgeS001G010082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05AtanDown ^ 2) 0 q11EdgeS001G010082P05AtanP0 q11EdgeS001G010082P05AtanP1 q11EdgeS001G010082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_02ce91e4158929d5 : q11EdgeS001G010082P05AtanP2 = N3.frac (1034208895786145037642773791780242477439681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanP2_exact : (q11EdgeS001G010082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G010082P05AtanP2 = N3.frac (1034208895786145037642773791780242477439681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_02ce91e4158929d5
  have hBridge2 : q11EdgeS001G010082P05AtanP1 = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58d4c254c8ba7a95
  have hBridge3 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge10 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1016960616634756922209 : Int) * (1016960616634756922209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1034208895786145037642773791780242477439681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P05AtanP1 * (q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (1034208895786145037642773791780242477439681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1034208895786145037642773791780242477439681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1034208895786145037642773791780242477439681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P05AtanP1 * (q11EdgeS001G010082P05AtanDown ^ 2)) = q11EdgeS001G010082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05AtanDown ^ 2) 1 q11EdgeS001G010082P05AtanP1 q11EdgeS001G010082P05AtanP2 q11EdgeS001G010082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0708544d1c481525 : q11EdgeS001G010082P05AtanP3 = N3.frac (1051749716387829117356920276796496666966459430478833030006775329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanP3_exact : (q11EdgeS001G010082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G010082P05AtanP3 = N3.frac (1051749716387829117356920276796496666966459430478833030006775329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0708544d1c481525
  have hBridge2 : q11EdgeS001G010082P05AtanP2 = N3.frac (1034208895786145037642773791780242477439681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_02ce91e4158929d5
  have hBridge3 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge10 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1034208895786145037642773791780242477439681 : Int) * (1016960616634756922209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1051749716387829117356920276796496666966459430478833030006775329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P05AtanP2 * (q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (1051749716387829117356920276796496666966459430478833030006775329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1051749716387829117356920276796496666966459430478833030006775329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1051749716387829117356920276796496666966459430478833030006775329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P05AtanP2 * (q11EdgeS001G010082P05AtanDown ^ 2)) = q11EdgeS001G010082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05AtanDown ^ 2) 2 q11EdgeS001G010082P05AtanP2 q11EdgeS001G010082P05AtanP3 q11EdgeS001G010082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c423f45518c601b7 : q11EdgeS001G010082P05AtanP4 = N3.frac (1069588040123197406998556996074367532906486016316119881881443784002553114252993381761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanP4_exact : (q11EdgeS001G010082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G010082P05AtanP4 = N3.frac (1069588040123197406998556996074367532906486016316119881881443784002553114252993381761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c423f45518c601b7
  have hBridge2 : q11EdgeS001G010082P05AtanP3 = N3.frac (1051749716387829117356920276796496666966459430478833030006775329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0708544d1c481525
  have hBridge3 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge10 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1051749716387829117356920276796496666966459430478833030006775329 : Int) * (1016960616634756922209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1069588040123197406998556996074367532906486016316119881881443784002553114252993381761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P05AtanP3 * (q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (1069588040123197406998556996074367532906486016316119881881443784002553114252993381761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1069588040123197406998556996074367532906486016316119881881443784002553114252993381761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1069588040123197406998556996074367532906486016316119881881443784002553114252993381761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P05AtanP3 * (q11EdgeS001G010082P05AtanDown ^ 2)) = q11EdgeS001G010082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05AtanDown ^ 2) 3 q11EdgeS001G010082P05AtanP3 q11EdgeS001G010082P05AtanP4 q11EdgeS001G010082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ac3ae8a0d2133c2 : q11EdgeS001G010082P05AtanP5 = N3.frac (1087728912828847963291012421089431943407410320012224917738317922164745241206157735160867733947858916430049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanP5_exact : (q11EdgeS001G010082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G010082P05AtanP5 = N3.frac (1087728912828847963291012421089431943407410320012224917738317922164745241206157735160867733947858916430049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3ac3ae8a0d2133c2
  have hBridge2 : q11EdgeS001G010082P05AtanP4 = N3.frac (1069588040123197406998556996074367532906486016316119881881443784002553114252993381761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c423f45518c601b7
  have hBridge3 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge10 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1069588040123197406998556996074367532906486016316119881881443784002553114252993381761 : Int) * (1016960616634756922209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1087728912828847963291012421089431943407410320012224917738317922164745241206157735160867733947858916430049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P05AtanP4 * (q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (1087728912828847963291012421089431943407410320012224917738317922164745241206157735160867733947858916430049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1087728912828847963291012421089431943407410320012224917738317922164745241206157735160867733947858916430049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1087728912828847963291012421089431943407410320012224917738317922164745241206157735160867733947858916430049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P05AtanP4 * (q11EdgeS001G010082P05AtanDown ^ 2)) = q11EdgeS001G010082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05AtanDown ^ 2) 4 q11EdgeS001G010082P05AtanP4 q11EdgeS001G010082P05AtanP5 q11EdgeS001G010082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8f7209edd5fdb0ea : q11EdgeS001G010082P05AtanP6 = N3.frac (1106177465921878984223754567780561359259994441137846622767852768966332267518120465296960916639429259832274342628679645083058241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanP6_exact : (q11EdgeS001G010082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G010082P05AtanP6 = N3.frac (1106177465921878984223754567780561359259994441137846622767852768966332267518120465296960916639429259832274342628679645083058241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f7209edd5fdb0ea
  have hBridge2 : q11EdgeS001G010082P05AtanP5 = N3.frac (1087728912828847963291012421089431943407410320012224917738317922164745241206157735160867733947858916430049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3ac3ae8a0d2133c2
  have hBridge3 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31889819953 : Int) * (31889819953 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1016960616634756922209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P05AtanDown ^ 2) = (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanDown) := pow_two q11EdgeS001G010082P05AtanDown
  have hBridge10 : (q11EdgeS001G010082P05AtanDown ^ 2) = N3.frac (1016960616634756922209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1087728912828847963291012421089431943407410320012224917738317922164745241206157735160867733947858916430049 : Int) * (1016960616634756922209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1106177465921878984223754567780561359259994441137846622767852768966332267518120465296960916639429259832274342628679645083058241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P05AtanP5 * (q11EdgeS001G010082P05AtanDown ^ 2)) = N3.frac (1106177465921878984223754567780561359259994441137846622767852768966332267518120465296960916639429259832274342628679645083058241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1106177465921878984223754567780561359259994441137846622767852768966332267518120465296960916639429259832274342628679645083058241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1106177465921878984223754567780561359259994441137846622767852768966332267518120465296960916639429259832274342628679645083058241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P05AtanP5 * (q11EdgeS001G010082P05AtanDown ^ 2)) = q11EdgeS001G010082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P05AtanDown ^ 2) 5 q11EdgeS001G010082P05AtanP5 q11EdgeS001G010082P05AtanP6 q11EdgeS001G010082P05AtanP5_exact hBridge19
def q11EdgeS001G010082P05AtanSeries : QI := ⟨((1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847 : Rat) / (45045 * 2 ^ 507)), ((1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G010082P05AtanShifted : QI := ⟨((1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847 : Rat) / (45045 * 2 ^ 507)), ((1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G010082P05AtanPositive : QI := ⟨((544604840224329319796680201842578878126598330969260787736785648388099486717092582412051666207997793736302448302991417824242973268573130356458017418505801143773282952444971 : Rat) / (859165191650390625 * 2 ^ 507)), ((544604840224656728964568261773046429138052576517459521300957132415938964324391589550808058819049816458066628413344291796238622653328935460716013461011887998121576208368597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G010082P05AtanValue : QI := ⟨((207925072287 : Rat) / 137438953472), ((831700289149 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_df29056fb7bfbc2d : q11EdgeS001G010082P05AtanSeries.lo = N3.frac (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_501e6cbc82f65dd8 : q11EdgeS001G010082P05AtanSeries.hi = N3.frac (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanSeries_exact : atser q11EdgeS001G010082P05AtanRatio = q11EdgeS001G010082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082P05AtanRatio q11EdgeS001G010082P05AtanDown q11EdgeS001G010082P05AtanUp q11EdgeS001G010082P05AtanH0 q11EdgeS001G010082P05AtanP6 q11EdgeS001G010082P05AtanSeries
    q11EdgeS001G010082P05AtanDown_exact q11EdgeS001G010082P05AtanUp_exact q11EdgeS001G010082P05AtanH0_exact q11EdgeS001G010082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P05AtanDown = N3.frac (31889819953) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G010082P05AtanUp = N3.frac (63779639907) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P05AtanH0 = N3.frac (8728008211034435983800931908399402375450314327964363921437844871382032402514745798242811280983017562416441640619846368037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a5bae6fa904be56e
  have hBridge7 : q11EdgeS001G010082P05AtanP6 = N3.frac (1106177465921878984223754567780561359259994441137846622767852768966332267518120465296960916639429259832274342628679645083058241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8f7209edd5fdb0ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (31889819953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31889819953 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (31889819953 : Int) * (8728008211034435983800931908399402375450314327964363921437844871382032402514745798242811280983017562416441640619846368037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (278334610398193791406316143152469630165911031216039758454821909828717455595407267933526515527105722916097263526298831995220904042261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanH0) = N3.frac (278334610398193791406316143152469630165911031216039758454821909828717455595407267933526515527105722916097263526298831995220904042261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31889819953 : Int) * (1106177465921878984223754567780561359259994441137846622767852768966332267518120465296960916639429259832274342628679645083058241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (35275800224314513970350060632183436560070172043666785254195935318748841929927091803284668309709240916731283764930026615814669036102882673 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanP6) = N3.frac (35275800224314513970350060632183436560070172043666785254195935318748841929927091803284668309709240916731283764930026615814669036102882673) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (35275800224314513970350060632183436560070172043666785254195935318748841929927091803284668309709240916731283764930026615814669036102882673 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (35275800224314513970350060632183436560070172043666785254195935318748841929927091803284668309709240916731283764930026615814669036102882673 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanP6) / (13 : Rat)) = N3.frac (35275800224314513970350060632183436560070172043666785254195935318748841929927091803284668309709240916731283764930026615814669036102882673) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((278334610398193791406316143152469630165911031216039758454821909828717455595407267933526515527105722916097263526298831995220904042261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (35275800224314513970350060632183436560070172043666785254195935318748841929927091803284668309709240916731283764930026615814669036102882673 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanH0) - ((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanP6) / (13 : Rat))) = N3.frac (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((278334610398193791406316143152469630165911031216039758454821909828717455595407267933526515527105722916097263526298831995220904042261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (35275800224314513970350060632183436560070172043666785254195935318748841929927091803284668309709240916731283764930026615814669036102882673 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1093579165258953603383506838477511510144699502277403095438455466959957302366644014219654455228194071356832892642391333831925869426066042009072044226413999737 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanH0) + ((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanP6) / (13 : Rat))) = N3.frac (1093579165258953603383506838477511510144699502277403095438455466959957302366644014219654455228194071356832892642391333831925869426066042009072044226413999737) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63779639907 : Int) * 549755813888 - (31889819953 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G010082P05AtanUp - q11EdgeS001G010082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1093579165258953603383506838477511510144699502277403095438455466959957302366644014219654455228194071356832892642391333831925869426066042009072044226413999737 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanH0) + ((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P05AtanUp - q11EdgeS001G010082P05AtanDown)) = N3.frac (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082P05AtanSeries.lo = N3.frac (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df29056fb7bfbc2d
  have hBridge52 : q11EdgeS001G010082P05AtanSeries.hi = N3.frac (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_501e6cbc82f65dd8
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanH0) - ((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanP6) / (13 : Rat))) = q11EdgeS001G010082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanH0) + ((q11EdgeS001G010082P05AtanDown * q11EdgeS001G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P05AtanUp - q11EdgeS001G010082P05AtanDown)) = q11EdgeS001G010082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3f0d1ca401ec3dc7 : q11EdgeS001G010082P05AtanShifted.lo = N3.frac (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_256d238f3d068bd1 : q11EdgeS001G010082P05AtanShifted.hi = N3.frac (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanShifted_exact : atanS q11EdgeS001G010082P05AtanReduced = q11EdgeS001G010082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082P05AtanReduced q11EdgeS001G010082P05AtanRatio q11EdgeS001G010082P05AtanIndex q11EdgeS001G010082P05AtanSeries q11EdgeS001G010082P05AtanShifted
    q11EdgeS001G010082P05AtanIndex_exact q11EdgeS001G010082P05AtanRatio_exact q11EdgeS001G010082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P05AtanSeries.lo = N3.frac (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df29056fb7bfbc2d
  have hBridge5 : q11EdgeS001G010082P05AtanSeries.hi = N3.frac (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_501e6cbc82f65dd8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082P05AtanSeries.lo) = N3.frac (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082P05AtanSeries.hi) = N3.frac (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082P05AtanShifted.lo = N3.frac (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f0d1ca401ec3dc7
  have hBridge17 : q11EdgeS001G010082P05AtanShifted.hi = N3.frac (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_256d238f3d068bd1
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082P05AtanSeries.lo) = q11EdgeS001G010082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082P05AtanSeries.hi) = q11EdgeS001G010082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9e0237a83c7a3d93 : q11EdgeS001G010082P05AtanPositive.lo = N3.frac (544604840224329319796680201842578878126598330969260787736785648388099486717092582412051666207997793736302448302991417824242973268573130356458017418505801143773282952444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_436bb49b21bcd90a : q11EdgeS001G010082P05AtanPositive.hi = N3.frac (544604840224656728964568261773046429138052576517459521300957132415938964324391589550808058819049816458066628413344291796238622653328935460716013461011887998121576208368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P05AtanPositive_exact : atanP q11EdgeS001G010082P05AtanMagnitude = q11EdgeS001G010082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082P05AtanMagnitude q11EdgeS001G010082P05AtanReduced q11EdgeS001G010082P05AtanShifted q11EdgeS001G010082P05AtanPositive
    q11EdgeS001G010082P05AtanReduced_exact q11EdgeS001G010082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P05AtanMagnitude = N3.frac (239040688710894768037) (13866091693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13866091693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13866091693749999999 rfl
  have hInt7 : (1 : Int) * 13866091693750000000 < (239040688710894768037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225174597017144768036 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082P05AtanShifted.lo = N3.frac (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f0d1ca401ec3dc7
  have hBridge24 : q11EdgeS001G010082P05AtanShifted.hi = N3.frac (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_256d238f3d068bd1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1093579165276119028609212877303510539345875427111686006001973975930959588163314530574041215769981081661092535689375514021423398885090145288426724501270181497 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544604840224329319796680201842578878126598330969260787736785648388099486717092582412051666207997793736302448302991417824242973268573130356458017418505801143773282952444971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P05AtanShifted.hi) = N3.frac (544604840224329319796680201842578878126598330969260787736785648388099486717092582412051666207997793736302448302991417824242973268573130356458017418505801143773282952444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1093579165258953358922211283977929695618779321246187734152163204349135490788812255290179880833447874594081506357351780884129378460981594413415624033437075847 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544604840224656728964568261773046429138052576517459521300957132415938964324391589550808058819049816458066628413344291796238622653328935460716013461011887998121576208368597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P05AtanShifted.lo) = N3.frac (544604840224656728964568261773046429138052576517459521300957132415938964324391589550808058819049816458066628413344291796238622653328935460716013461011887998121576208368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082P05AtanPositive.lo = N3.frac (544604840224329319796680201842578878126598330969260787736785648388099486717092582412051666207997793736302448302991417824242973268573130356458017418505801143773282952444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e0237a83c7a3d93
  have hBridge46 : q11EdgeS001G010082P05AtanPositive.hi = N3.frac (544604840224656728964568261773046429138052576517459521300957132415938964324391589550808058819049816458066628413344291796238622653328935460716013461011887998121576208368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_436bb49b21bcd90a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (544604840224329319796680201842578878126598330969260787736785648388099486717092582412051666207997793736302448302991417824242973268573130356458017418505801143773282952444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544604840224329319796680201842578878126598330969260787736785648388099486717092582412051666207997793736302448302991417824242973268573130356458017418505801143773282952444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P05AtanShifted.hi) = q11EdgeS001G010082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (544604840224656728964568261773046429138052576517459521300957132415938964324391589550808058819049816458066628413344291796238622653328935460716013461011887998121576208368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544604840224656728964568261773046429138052576517459521300957132415938964324391589550808058819049816458066628413344291796238622653328935460716013461011887998121576208368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P05AtanShifted.lo) = q11EdgeS001G010082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082P05AtanValue_exact : atanI q11EdgeS001G010082P05AtanArgument = q11EdgeS001G010082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082P05AtanArgument q11EdgeS001G010082P05AtanMagnitude q11EdgeS001G010082P05AtanPositive q11EdgeS001G010082P05AtanValue
    q11EdgeS001G010082P05AtanMagnitude_exact q11EdgeS001G010082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P05AtanArgument = N3.frac (239040688710894768037) (13866091693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13866091693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13866091693749999999 rfl
  have hInt7 : (0 : Int) * 13866091693750000000 ≤ (239040688710894768037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239040688710894768037 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P05AtanPositive.lo = N3.frac (544604840224329319796680201842578878126598330969260787736785648388099486717092582412051666207997793736302448302991417824242973268573130356458017418505801143773282952444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e0237a83c7a3d93
  have hBridge10 : q11EdgeS001G010082P05AtanPositive.hi = N3.frac (544604840224656728964568261773046429138052576517459521300957132415938964324391589550808058819049816458066628413344291796238622653328935460716013461011887998121576208368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_436bb49b21bcd90a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1663400578296 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (544604840224329319796680201842578878126598330969260787736785648388099486717092582412051666207997793736302448302991417824242973268573130356458017418505801143773282952444971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 359572096993939909636526030349447764785389638349410812095604068098830198067947035310918399506943324753107700042811388135194858728123495966202733194865745742201263275114496 rfl
  have hInt13 : (544604840224329319796680201842578878126598330969260787736785648388099486717092582412051666207997793736302448302991417824242973268573130356458017418505801143773282952444971 : Int) * 1099511627776 < ((1663400578296 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 412961435458797723689130523597166395271106191628869159949788531761469068402001126378722829043864599581974484839840865318303676928768511549179708609454257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G010082P05AtanPositive.lo) = N3.frac (1663400578296) 1099511627776 := root129_rdn_cert (1663400578296 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1663400578298 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (544604840224656728964568261773046429138052576517459521300957132415938964324391589550808058819049816458066628413344291796238622653328935460716013461011887998121576208368597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 359577225697927644579329258828775577250719899692285687091419135903071568814283534977169627795227750944549796223879253357709886771189848848084463903917887210190240871350271 rfl
  have hInt17 : (544604840224656728964568261773046429138052576517459521300957132415938964324391589550808058819049816458066628413344291796238622653328935460716013461011887998121576208368597 : Int) * 1099511627776 ≤ (1663400578298 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 407832731471062780885902044269353929940844848753994164134720727520098322065501460127494540759438408139878303771975642803275633862415629667448999557312789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G010082P05AtanPositive.hi) = N3.frac (1663400578298) 1099511627776 := root129_rup_cert (1663400578298 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082P05AtanValue.lo = N3.frac (207925072287) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G010082P05AtanValue.hi = N3.frac (831700289149) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663400578296 : Int) * 137438953472 = (207925072287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082P05AtanPositive.lo) = q11EdgeS001G010082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663400578298 : Int) * 549755813888 = (831700289149 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082P05AtanPositive.hi) = q11EdgeS001G010082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082P05 : EV := ⟨⟨((-408882976833 : Rat) / 549755813888), ((-817765953663 : Rat) / 1099511627776)⟩, ⟨((467683283867 : Rat) / 1099511627776), ((116920820967 : Rat) / 274877906944)⟩, ⟨((207925072287 : Rat) / 137438953472), ((831700289149 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G010082P05AtU_exact : edge q11EdgeS001G010082P05U q11EdgeS001G010082Y = q11EdgeS001G010082P05 := by
  refine q11Edge082_exact q11EdgeS001G010082P05U q11EdgeS001G010082Y q11EdgeS001G010082P05LogArgument q11EdgeS001G010082P05AtanArgument q11EdgeS001G010082P05LogValue q11EdgeS001G010082P05AtanValue q11EdgeS001G010082P05
    q11EdgeS001G010082P05LogArgument_exact q11EdgeS001G010082P05AtanArgument_exact q11EdgeS001G010082P05LogValue_exact q11EdgeS001G010082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P05U = N3.frac (239040688710894768037) (156484648155584502500) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (156484648155584502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156484648155584502499 rfl
  have hInt18 : (0 : Int) * 156484648155584502500 ≤ (239040688710894768037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239040688710894768037 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082P05LogValue.lo = N3.frac (467683283867) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G010082P05LogValue.hi = N3.frac (116920820967) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (467683283867 : Int) * (1099511627776 : Int) = (467683283867 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.lo) = N3.frac (467683283867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (116920820967 : Int) * (274877906944 : Int) = (116920820967 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.hi) = N3.frac (116920820967) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082P05AtanValue.lo = N3.frac (207925072287) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G010082P05AtanValue.hi = N3.frac (831700289149) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((467683283867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631828343909 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631828343909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (239040688710894768037 : Int) * (-631828343909 : Int) * (172056690215501352448494141440000 : Int) = (-151032682475071433374390416836633 : Int) * 156484648155584502500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.lo) - (1 : Rat))) = N3.frac (-151032682475071433374390416836633) (172056690215501352448494141440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268838578461720863200772096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (207925072287 : Int) * (268838578461720863200772096 : Int) = (36038851472014237701328125 : Int) * 62593859262233801 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082P05AtanValue.lo) = N3.frac (36038851472014237701328125) (268838578461720863200772096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268838578461720863200772096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172056690215501352448494141440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-151032682475071433374390416836633 : Int) * 268838578461720863200772096 + (36038851472014237701328125 : Int) * 172056690215501352448494141440000) * (172056690215501352448494141440000 : Int) = (-127967817532982321245540416836633 : Int) * 172056690215501352448494141440000 * 268838578461720863200772096 := rfl
  have hBridge57 : ((q11EdgeS001G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P05AtanValue.lo)) = N3.frac (-127967817532982321245540416836633) (172056690215501352448494141440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((116920820967 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157957085977 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.hi) - (1 : Rat)) = N3.frac (-157957085977) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156484648155584502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (239040688710894768037 : Int) * (-157957085977 : Int) * (43014172553875338112123535360000 : Int) = (-37758170618708098171419880517149 : Int) * 156484648155584502500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.hi) - (1 : Rat))) = N3.frac (-37758170618708098171419880517149) (43014172553875338112123535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (831700289149 : Int) * (1075354313846883452803088384 : Int) = (144155405888230276951484375 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082P05AtanValue.hi) = N3.frac (144155405888230276951484375) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43014172553875338112123535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-37758170618708098171419880517149 : Int) * 1075354313846883452803088384 + (144155405888230276951484375 : Int) * 43014172553875338112123535360000) * (43014172553875338112123535360000 : Int) = (-31991954383178887093360505517149 : Int) * 43014172553875338112123535360000 * 1075354313846883452803088384 := rfl
  have hBridge77 : ((q11EdgeS001G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P05AtanValue.hi)) = N3.frac (-31991954383178887093360505517149) (43014172553875338112123535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172056690215501352448494141440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-817765953666 : Int) * 172056690215501352448494141440000 ≤ (-127967817532982321245540416836633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63449940840504223451584021921792 rfl
  have hInt80 : (-127967817532982321245540416836633 : Int) * 1099511627776 < ((-817765953666 : Int)+1) * 172056690215501352448494141440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108606749374997128996910119518207 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P05AtanValue.lo))) = N3.frac (-817765953666) 1099511627776 := root129_rdn_cert (-817765953666 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43014172553875338112123535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-817765953663 : Int)-1) * 43014172553875338112123535360000 < (-31991954383178887093360505517149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3164108814221550698899886309375 rfl
  have hInt84 : (-31991954383178887093360505517149 : Int) * 1099511627776 ≤ (-817765953663 : Int) * 43014172553875338112123535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39850063739653787413223649050624 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P05AtanValue.hi))) = N3.frac (-817765953663) 1099511627776 := root129_rup_cert (-817765953663 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082P05.g.lo = N3.frac (-408882976833) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-817765953666 : Int) * 549755813888 = (-408882976833 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P05AtanValue.lo))) = q11EdgeS001G010082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082P05.g.hi = N3.frac (-817765953663) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-817765953663 : Int) * 1099511627776 = (-817765953663 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P05AtanValue.hi))) = q11EdgeS001G010082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082P05.l.lo = N3.frac (467683283867) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (467683283867 : Int) * 1099511627776 = (467683283867 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.lo) = q11EdgeS001G010082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082P05.l.hi = N3.frac (116920820967) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (116920820967 : Int) * 274877906944 = (116920820967 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P05LogValue.hi) = q11EdgeS001G010082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082P05.a.lo = N3.frac (207925072287) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (207925072287 : Int) * 137438953472 = (207925072287 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G010082P05AtanValue.lo = q11EdgeS001G010082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082P05.a.hi = N3.frac (831700289149) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (831700289149 : Int) * 549755813888 = (831700289149 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G010082P05AtanValue.hi = q11EdgeS001G010082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082P05_exact : edge (q11EdgeS001G010082X - pinnedEdge 5) q11EdgeS001G010082Y = q11EdgeS001G010082P05 := by
  rw [q11EdgeS001G010082P05U_exact]
  exact q11EdgeS001G010082P05AtU_exact

end Li2Lean.P0.Q11Data
end
