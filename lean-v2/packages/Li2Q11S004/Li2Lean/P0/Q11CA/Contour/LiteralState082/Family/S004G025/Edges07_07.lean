/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G025.Coordinates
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
def q11EdgeS004G025082P07U : Rat := ((649404778586018825723 : Rat) / 743781541259395525625)
def q11EdgeS004G025082P07LogArgument : Rat := ((811040491774353682644638135589763846472729 : Rat) / 553210981118201888623021014964270031640625)
def q11EdgeS004G025082P07AtanArgument : Rat := ((649404778586018825723 : Rat) / 623950258693750000000)
theorem q11EdgeS004G025082P07U_exact : q11EdgeS004G025082X - pinnedEdge 7 = q11EdgeS004G025082P07U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (743781541259395525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 32 - (36 : Int) * 5950252330075164205000) * (743781541259395525625 : Int) = (649404778586018825723 : Int) * 5950252330075164205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G025082X - pinnedEdge 7) = N3.frac (649404778586018825723) (743781541259395525625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082P07U = N3.frac (649404778586018825723) (743781541259395525625) := rfl
  have hInt9 : (743781541259395525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (743781541259395525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (649404778586018825723 : Int) * 743781541259395525625 = (649404778586018825723 : Int) * 743781541259395525625 := rfl
  have hBridge12 : (q11EdgeS004G025082X - pinnedEdge 7) = q11EdgeS004G025082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082P07LogArgument_exact : q11EdgeS004G025082P07U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082P07LogArgument := by
  have hBridge1 : q11EdgeS004G025082P07U = N3.frac (649404778586018825723) (743781541259395525625) := rfl
  have hInt2 : (743781541259395525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (743781541259395525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (553210981118201888623021014964270031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (649404778586018825723 : Int) * (649404778586018825723 : Int) * (553210981118201888623021014964270031640625 : Int) = (421726566450356135188349073089763846472729 : Int) * 743781541259395525625 * 743781541259395525625 := rfl
  have hBridge6 : (q11EdgeS004G025082P07U * q11EdgeS004G025082P07U) = N3.frac (421726566450356135188349073089763846472729) (553210981118201888623021014964270031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07U ^ 2) = (q11EdgeS004G025082P07U * q11EdgeS004G025082P07U) := pow_two q11EdgeS004G025082P07U
  have hBridge8 : (q11EdgeS004G025082P07U ^ 2) = N3.frac (421726566450356135188349073089763846472729) (553210981118201888623021014964270031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt10 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998320413910000000 : Int) * (998320413910000000 : Int) * (1416220111662596834874933798308531281 : Int) = (996643648829433721488100000000000000 : Int) * 1190050466015032841 * 1190050466015032841 := rfl
  have hBridge14 : (q11EdgeS004G025082Y * q11EdgeS004G025082Y) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G025082Y ^ 2) = (q11EdgeS004G025082Y * q11EdgeS004G025082Y) := pow_two q11EdgeS004G025082Y
  have hBridge16 : (q11EdgeS004G025082Y ^ 2) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := hBridge15.trans hBridge14
  have hInt17 : (553210981118201888623021014964270031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (553210981118201888623021014964270031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((421726566450356135188349073089763846472729 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 553210981118201888623021014964270031640625) * (553210981118201888623021014964270031640625 : Int) = (811040491774353682644638135589763846472729 : Int) * 553210981118201888623021014964270031640625 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082P07U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (811040491774353682644638135589763846472729) (553210981118201888623021014964270031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082P07LogArgument = N3.frac (811040491774353682644638135589763846472729) (553210981118201888623021014964270031640625) := rfl
  have hInt23 : (553210981118201888623021014964270031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (553210981118201888623021014964270031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (811040491774353682644638135589763846472729 : Int) * 553210981118201888623021014964270031640625 = (811040491774353682644638135589763846472729 : Int) * 553210981118201888623021014964270031640625 := rfl
  have hBridge26 : ((q11EdgeS004G025082P07U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082P07AtanArgument_exact : q11EdgeS004G025082P07U / q11EdgeS004G025082Y = q11EdgeS004G025082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G025082P07U = N3.frac (649404778586018825723) (743781541259395525625) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (743781541259395525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (623950258693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (649404778586018825723 : Int) * 1190050466015032841 * (623950258693750000000 : Int) = (649404778586018825723 : Int) * 743781541259395525625 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082P07U / q11EdgeS004G025082Y) = N3.frac (649404778586018825723) (623950258693750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082P07AtanArgument = N3.frac (649404778586018825723) (623950258693750000000) := rfl
  have hInt10 : (623950258693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (623950258693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (649404778586018825723 : Int) * 623950258693750000000 = (649404778586018825723 : Int) * 623950258693750000000 := rfl
  have hBridge13 : (q11EdgeS004G025082P07U / q11EdgeS004G025082Y) = q11EdgeS004G025082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082P07LogK : Int := 1
def q11EdgeS004G025082P07LogDown : Rat := ((805975009299 : Rat) / 1099511627776)
def q11EdgeS004G025082P07LogUp : Rat := ((201493752325 : Rat) / 274877906944)
def q11EdgeS004G025082P07LogY : Rat := ((-293536618477 : Rat) / 1905486637075)
theorem q11EdgeS004G025082P07LogK_exact : logRed q11EdgeS004G025082P07LogArgument = q11EdgeS004G025082P07LogK := by
  have hBridge1 : q11EdgeS004G025082P07LogArgument = N3.frac (811040491774353682644638135589763846472729) (553210981118201888623021014964270031640625) := rfl
  have hInt2 : (553210981118201888623021014964270031640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27793160879764031920299452622762197512994 : Int) * 811040491774353682644638135589763846472729 + (-40746441479387847788994744706517122590753 : Int) * 553210981118201888623021014964270031640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082P07LogArgument.num = (811040491774353682644638135589763846472729 : Int) ∧ q11EdgeS004G025082P07LogArgument.den = (553210981118201888623021014964270031640625 : Nat) := N3.canonical hInt2 (27793160879764031920299452622762197512994) (-40746441479387847788994744706517122590753) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 811040491774353682644638135589763846472729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (811040491774353682644638135589763846472729 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 811040491774353682644638135589763846472729 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 553210981118201888623021014964270031640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (553210981118201888623021014964270031640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 553210981118201888623021014964270031640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (553210981118201888623021014964270031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1106421962236403777246042029928540063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (811040491774353682644638135589763846472729 : Int) * 1 * (1106421962236403777246042029928540063281250 : Int) = (811040491774353682644638135589763846472729 : Int) * 553210981118201888623021014964270031640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082P07LogArgument / pow2z (1 : Int)) = N3.frac (811040491774353682644638135589763846472729) (1106421962236403777246042029928540063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1106421962236403777246042029928540063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106421962236403777246042029928540063281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (811040491774353682644638135589763846472729 : Int) * 3 ≤ (4 : Int) * 1106421962236403777246042029928540063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1992566373622554061050253712944868713706813 rfl
  have hBridge42 : (q11EdgeS004G025082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1106421962236403777246042029928540063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106421962236403777246042029928540063281249 rfl
  have hInt45 : (2 : Int) * 1106421962236403777246042029928540063281250 ≤ (811040491774353682644638135589763846472729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220277550850253493441830346912211412855687 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G025082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 811040491774353682644638135589763846472729 : Int) - (Nat.log2 553210981118201888623021014964270031640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G025082P07LogDown_exact : rdn (q11EdgeS004G025082P07LogArgument / pow2z q11EdgeS004G025082P07LogK) = q11EdgeS004G025082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P07LogArgument = N3.frac (811040491774353682644638135589763846472729) (553210981118201888623021014964270031640625) := rfl
  have hInt10 : (553210981118201888623021014964270031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1106421962236403777246042029928540063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (811040491774353682644638135589763846472729 : Int) * 1 * (1106421962236403777246042029928540063281250 : Int) = (811040491774353682644638135589763846472729 : Int) * 553210981118201888623021014964270031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P07LogArgument / pow2z q11EdgeS004G025082P07LogK) = N3.frac (811040491774353682644638135589763846472729) (1106421962236403777246042029928540063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1106421962236403777246042029928540063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (805975009299 : Int) * 1106421962236403777246042029928540063281250 ≤ (811040491774353682644638135589763846472729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 963794892748747338187130790065701580576954 rfl
  have hInt18 : (811040491774353682644638135589763846472729 : Int) * 1099511627776 < ((805975009299 : Int)+1) * 1106421962236403777246042029928540063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142627069487656439058911239862838482704295 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082P07LogArgument / pow2z q11EdgeS004G025082P07LogK)) = N3.frac (805975009299) 1099511627776 := root129_rdn_cert (805975009299 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P07LogDown = N3.frac (805975009299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (805975009299 : Int) * 1099511627776 = (805975009299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082P07LogArgument / pow2z q11EdgeS004G025082P07LogK)) = q11EdgeS004G025082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P07LogUp_exact : rup (q11EdgeS004G025082P07LogArgument / pow2z q11EdgeS004G025082P07LogK) = q11EdgeS004G025082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P07LogArgument = N3.frac (811040491774353682644638135589763846472729) (553210981118201888623021014964270031640625) := rfl
  have hInt10 : (553210981118201888623021014964270031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1106421962236403777246042029928540063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (811040491774353682644638135589763846472729 : Int) * 1 * (1106421962236403777246042029928540063281250 : Int) = (811040491774353682644638135589763846472729 : Int) * 553210981118201888623021014964270031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P07LogArgument / pow2z q11EdgeS004G025082P07LogK) = N3.frac (811040491774353682644638135589763846472729) (1106421962236403777246042029928540063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1106421962236403777246042029928540063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((805975009300 : Int)-1) * 1106421962236403777246042029928540063281250 < (811040491774353682644638135589763846472729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963794892748747338187130790065701580576953 rfl
  have hInt18 : (811040491774353682644638135589763846472729 : Int) * 1099511627776 ≤ (805975009300 : Int) * 1106421962236403777246042029928540063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142627069487656439058911239862838482704296 rfl
  have hBridge19 : (rup (q11EdgeS004G025082P07LogArgument / pow2z q11EdgeS004G025082P07LogK)) = N3.frac (805975009300) 1099511627776 := root129_rup_cert (805975009300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P07LogUp = N3.frac (201493752325) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (805975009300 : Int) * 274877906944 = (201493752325 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082P07LogArgument / pow2z q11EdgeS004G025082P07LogK)) = q11EdgeS004G025082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P07LogY_exact : logCoordinate q11EdgeS004G025082P07LogDown = q11EdgeS004G025082P07LogY := by
  have hBridge1 : q11EdgeS004G025082P07LogDown = N3.frac (805975009299) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((805975009299 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-293536618477 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082P07LogDown - (1 : Rat)) = N3.frac (-293536618477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((805975009299 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1905486637075 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082P07LogDown + (1 : Rat)) = N3.frac (1905486637075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-293536618477 : Int) * 1099511627776 * (1905486637075 : Int) = (-293536618477 : Int) * 1099511627776 * (1905486637075 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082P07LogDown - (1 : Rat)) / (q11EdgeS004G025082P07LogDown + (1 : Rat))) = N3.frac (-293536618477) (1905486637075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082P07LogDown = ((q11EdgeS004G025082P07LogDown - (1 : Rat)) / (q11EdgeS004G025082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082P07LogDown = N3.frac (-293536618477) (1905486637075) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt23 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-293536618477 : Int) * 1905486637075 = (-293536618477 : Int) * 1905486637075 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082P07LogDown = q11EdgeS004G025082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082P07LogH0 : Rat := ((62974613017299108157787121946773470321779447463389577597928202091738457835318107623889365568181464804457783545893685471339716 : Rat) / 62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875)
def q11EdgeS004G025082P07LogH1 : Rat := ((5818440079096284333579390053198874764174483656382056725921512360401823376729925417900342074014098529 : Rat) / 17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875)
def q11EdgeS004G025082P07LogH2 : Rat := ((964132379434992860682522823463009532222911208251589358632508217298519865376 : Rat) / 4738824655984461854411241099281153635716163232553016306755641936115966796875)
def q11EdgeS004G025082P07LogH3 : Rat := ((189957481242791925849031641351288108928588956606569 : Rat) / 1305145181930944266140731930114963595625068194921875)
def q11EdgeS004G025082P07LogH4 : Rat := ((40715146282267527130307636 : Rat) / 359457053083067883691006875)
def q11EdgeS004G025082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P07LogP1 : Rat := ((86163746386911857799529 : Rat) / 3630879324071392764555625)
def q11EdgeS004G025082P07LogP2 : Rat := ((7424191191428066229354257057150949869952621841 : Rat) / 13183284665969134001421534647625894905303719140625)
def q11EdgeS004G025082P07LogP3 : Rat := ((639696126946152882391589694900795801380339674486095603093418524912889 : Rat) / 47866915717014766206174152517991450865819830631848649563188302385009765625)
def q11EdgeS004G025082P07LogP4 : Rat := ((55118614846878089539456162420812902569797688570351375104670498126891877320118466029950229281 : Rat) / 173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625)
def q11EdgeS004G025082P07LogP5 : Rat := ((4749226350864278269785261043194518674268976976353473993059654043515083876326704785953214881926304481147561683808649 : Rat) / 631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625)
def q11EdgeS004G025082P07LogP6 : Rat := ((409211134829908543834472362477035417857257276957227059886366397836139200239481652051752358949277925926790438722901622651034062745038326321 : Rat) / 2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625)
theorem q11EdgeS004G025082P07LogH6_exact : hsum (q11EdgeS004G025082P07LogY ^ 2) 6 0 = q11EdgeS004G025082P07LogH6 := by
  have hBridge1 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt2 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge6 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge8 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082P07LogH5_exact : hsum (q11EdgeS004G025082P07LogY ^ 2) 5 1 = q11EdgeS004G025082P07LogH5 := by
  have hBridge1 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt2 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge6 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge8 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86163746386911857799529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3630879324071392764555625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH6)) = q11EdgeS004G025082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 5 0 q11EdgeS004G025082P07LogH6 q11EdgeS004G025082P07LogH5 q11EdgeS004G025082P07LogH6_exact hBridge32
theorem q11EdgeS004G025082P07LogH4_exact : hsum (q11EdgeS004G025082P07LogY ^ 2) 4 2 = q11EdgeS004G025082P07LogH4 := by
  have hBridge1 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt2 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge6 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge8 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P07LogH4 = N3.frac (40715146282267527130307636) (359457053083067883691006875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39939672564785320410111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86163746386911857799529 : Int) * (1 : Int) * (39939672564785320410111875 : Int) = (86163746386911857799529 : Int) * 3630879324071392764555625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH5) = N3.frac (86163746386911857799529) (39939672564785320410111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39939672564785320410111875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (359457053083067883691006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39939672564785320410111875 + (86163746386911857799529 : Int) * 9) * (359457053083067883691006875 : Int) = (40715146282267527130307636 : Int) * 9 * 39939672564785320410111875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH5)) = N3.frac (40715146282267527130307636) (359457053083067883691006875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359457053083067883691006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359457053083067883691006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40715146282267527130307636 : Int) * 359457053083067883691006875 = (40715146282267527130307636 : Int) * 359457053083067883691006875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH5)) = q11EdgeS004G025082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 4 1 q11EdgeS004G025082P07LogH5 q11EdgeS004G025082P07LogH4 q11EdgeS004G025082P07LogH5_exact hBridge32
theorem q11EdgeS004G025082P07LogH3_exact : hsum (q11EdgeS004G025082P07LogY ^ 2) 3 3 = q11EdgeS004G025082P07LogH3 := by
  have hBridge1 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt2 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge6 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge8 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P07LogH3 = N3.frac (189957481242791925849031641351288108928588956606569) (1305145181930944266140731930114963595625068194921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P07LogH4 = N3.frac (40715146282267527130307636) (359457053083067883691006875) := rfl
  have hInt19 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359457053083067883691006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1305145181930944266140731930114963595625068194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86163746386911857799529 : Int) * (40715146282267527130307636 : Int) * (1305145181930944266140731930114963595625068194921875 : Int) = (3508169538371316400355651334864738125007785903444 : Int) * 3630879324071392764555625 * 359457053083067883691006875 := rfl
  have hBridge23 : ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH4) = N3.frac (3508169538371316400355651334864738125007785903444) (1305145181930944266140731930114963595625068194921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1305145181930944266140731930114963595625068194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1305145181930944266140731930114963595625068194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1305145181930944266140731930114963595625068194921875 + (3508169538371316400355651334864738125007785903444 : Int) * 7) * (1305145181930944266140731930114963595625068194921875 : Int) = (189957481242791925849031641351288108928588956606569 : Int) * 7 * 1305145181930944266140731930114963595625068194921875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH4)) = N3.frac (189957481242791925849031641351288108928588956606569) (1305145181930944266140731930114963595625068194921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1305145181930944266140731930114963595625068194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1305145181930944266140731930114963595625068194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189957481242791925849031641351288108928588956606569 : Int) * 1305145181930944266140731930114963595625068194921875 = (189957481242791925849031641351288108928588956606569 : Int) * 1305145181930944266140731930114963595625068194921875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH4)) = q11EdgeS004G025082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 3 2 q11EdgeS004G025082P07LogH4 q11EdgeS004G025082P07LogH3 q11EdgeS004G025082P07LogH4_exact hBridge32
theorem q11EdgeS004G025082P07LogH2_exact : hsum (q11EdgeS004G025082P07LogY ^ 2) 2 4 = q11EdgeS004G025082P07LogH2 := by
  have hBridge1 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt2 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge6 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge8 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P07LogH2 = N3.frac (964132379434992860682522823463009532222911208251589358632508217298519865376) (4738824655984461854411241099281153635716163232553016306755641936115966796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P07LogH3 = N3.frac (189957481242791925849031641351288108928588956606569) (1305145181930944266140731930114963595625068194921875) := rfl
  have hInt19 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1305145181930944266140731930114963595625068194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4738824655984461854411241099281153635716163232553016306755641936115966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86163746386911857799529 : Int) * (189957481242791925849031641351288108928588956606569 : Int) * (4738824655984461854411241099281153635716163232553016306755641936115966796875 : Int) = (16367448238100489800274603606778805079678561740986097281379830075326506001 : Int) * 3630879324071392764555625 * 1305145181930944266140731930114963595625068194921875 := rfl
  have hBridge23 : ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH3) = N3.frac (16367448238100489800274603606778805079678561740986097281379830075326506001) (4738824655984461854411241099281153635716163232553016306755641936115966796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4738824655984461854411241099281153635716163232553016306755641936115966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4738824655984461854411241099281153635716163232553016306755641936115966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4738824655984461854411241099281153635716163232553016306755641936115966796875 + (16367448238100489800274603606778805079678561740986097281379830075326506001 : Int) * 5) * (4738824655984461854411241099281153635716163232553016306755641936115966796875 : Int) = (964132379434992860682522823463009532222911208251589358632508217298519865376 : Int) * 5 * 4738824655984461854411241099281153635716163232553016306755641936115966796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH3)) = N3.frac (964132379434992860682522823463009532222911208251589358632508217298519865376) (4738824655984461854411241099281153635716163232553016306755641936115966796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4738824655984461854411241099281153635716163232553016306755641936115966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4738824655984461854411241099281153635716163232553016306755641936115966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (964132379434992860682522823463009532222911208251589358632508217298519865376 : Int) * 4738824655984461854411241099281153635716163232553016306755641936115966796875 = (964132379434992860682522823463009532222911208251589358632508217298519865376 : Int) * 4738824655984461854411241099281153635716163232553016306755641936115966796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH3)) = q11EdgeS004G025082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 2 3 q11EdgeS004G025082P07LogH3 q11EdgeS004G025082P07LogH2 q11EdgeS004G025082P07LogH3_exact hBridge32
theorem q11EdgeS004G025082P07LogH1_exact : hsum (q11EdgeS004G025082P07LogY ^ 2) 1 5 = q11EdgeS004G025082P07LogH1 := by
  have hBridge1 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt2 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge6 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge8 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P07LogH1 = N3.frac (5818440079096284333579390053198874764174483656382056725921512360401823376729925417900342074014098529) (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P07LogH2 = N3.frac (964132379434992860682522823463009532222911208251589358632508217298519865376) (4738824655984461854411241099281153635716163232553016306755641936115966796875) := rfl
  have hInt19 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4738824655984461854411241099281153635716163232553016306755641936115966796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86163746386911857799529 : Int) * (964132379434992860682522823463009532222911208251589358632508217298519865376 : Int) * (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 : Int) = (83073257825046598451535778905767193709626716169967511412902482750350195097032365428486452676207904 : Int) * 3630879324071392764555625 * 4738824655984461854411241099281153635716163232553016306755641936115966796875 := rfl
  have hBridge23 : ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH2) = N3.frac (83073257825046598451535778905767193709626716169967511412902482750350195097032365428486452676207904) (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 + (83073257825046598451535778905767193709626716169967511412902482750350195097032365428486452676207904 : Int) * 3) * (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 : Int) = (5818440079096284333579390053198874764174483656382056725921512360401823376729925417900342074014098529 : Int) * 3 * 17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH2)) = N3.frac (5818440079096284333579390053198874764174483656382056725921512360401823376729925417900342074014098529) (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5818440079096284333579390053198874764174483656382056725921512360401823376729925417900342074014098529 : Int) * 17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 = (5818440079096284333579390053198874764174483656382056725921512360401823376729925417900342074014098529 : Int) * 17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH2)) = q11EdgeS004G025082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 1 4 q11EdgeS004G025082P07LogH2 q11EdgeS004G025082P07LogH1 q11EdgeS004G025082P07LogH2_exact hBridge32
theorem q11EdgeS004G025082P07LogH0_exact : hsum (q11EdgeS004G025082P07LogY ^ 2) 0 6 = q11EdgeS004G025082P07LogH0 := by
  have hBridge1 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt2 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge6 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge8 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P07LogH0 = N3.frac (62974613017299108157787121946773470321779447463389577597928202091738457835318107623889365568181464804457783545893685471339716) (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P07LogH1 = N3.frac (5818440079096284333579390053198874764174483656382056725921512360401823376729925417900342074014098529) (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875) := rfl
  have hInt19 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86163746386911857799529 : Int) * (5818440079096284333579390053198874764174483656382056725921512360401823376729925417900342074014098529 : Int) * (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 : Int) = (501338595342695613360695666683736712019041684610884499522485019566644983000243209183204401263286918312198538130776535792841 : Int) * 3630879324071392764555625 * 17206100463813713205383562822879322711394570820636267643525829632954419544898679157415566864013671875 := rfl
  have hBridge23 : ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH1) = N3.frac (501338595342695613360695666683736712019041684610884499522485019566644983000243209183204401263286918312198538130776535792841) (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 + (501338595342695613360695666683736712019041684610884499522485019566644983000243209183204401263286918312198538130776535792841 : Int) * 1) * (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 : Int) = (62974613017299108157787121946773470321779447463389577597928202091738457835318107623889365568181464804457783545893685471339716 : Int) * 1 * 62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH1)) = N3.frac (62974613017299108157787121946773470321779447463389577597928202091738457835318107623889365568181464804457783545893685471339716) (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62974613017299108157787121946773470321779447463389577597928202091738457835318107623889365568181464804457783545893685471339716 : Int) * 62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 = (62974613017299108157787121946773470321779447463389577597928202091738457835318107623889365568181464804457783545893685471339716 : Int) * 62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P07LogY ^ 2) * q11EdgeS004G025082P07LogH1)) = q11EdgeS004G025082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 0 5 q11EdgeS004G025082P07LogH1 q11EdgeS004G025082P07LogH0 q11EdgeS004G025082P07LogH1_exact hBridge32
theorem q11EdgeS004G025082P07LogP0_exact : (q11EdgeS004G025082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P07LogP0 := by
  have hBridge1 : q11EdgeS004G025082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082P07LogP1_exact : (q11EdgeS004G025082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P07LogP1 := by
  have hBridge1 : q11EdgeS004G025082P07LogP1 = N3.frac (86163746386911857799529) (3630879324071392764555625) := rfl
  have hBridge2 : q11EdgeS004G025082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt4 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge8 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge10 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (86163746386911857799529 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1 * 3630879324071392764555625 := rfl
  have hBridge15 : (q11EdgeS004G025082P07LogP0 * (q11EdgeS004G025082P07LogY ^ 2)) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86163746386911857799529 : Int) * 3630879324071392764555625 = (86163746386911857799529 : Int) * 3630879324071392764555625 := rfl
  have hBridge19 : (q11EdgeS004G025082P07LogP0 * (q11EdgeS004G025082P07LogY ^ 2)) = q11EdgeS004G025082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 0 q11EdgeS004G025082P07LogP0 q11EdgeS004G025082P07LogP1 q11EdgeS004G025082P07LogP0_exact hBridge19
theorem q11EdgeS004G025082P07LogP2_exact : (q11EdgeS004G025082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P07LogP2 := by
  have hBridge1 : q11EdgeS004G025082P07LogP2 = N3.frac (7424191191428066229354257057150949869952621841) (13183284665969134001421534647625894905303719140625) := rfl
  have hBridge2 : q11EdgeS004G025082P07LogP1 = N3.frac (86163746386911857799529) (3630879324071392764555625) := rfl
  have hBridge3 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt4 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge8 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge10 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge9.trans hBridge8
  have hInt11 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13183284665969134001421534647625894905303719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86163746386911857799529 : Int) * (86163746386911857799529 : Int) * (13183284665969134001421534647625894905303719140625 : Int) = (7424191191428066229354257057150949869952621841 : Int) * 3630879324071392764555625 * 3630879324071392764555625 := rfl
  have hBridge15 : (q11EdgeS004G025082P07LogP1 * (q11EdgeS004G025082P07LogY ^ 2)) = N3.frac (7424191191428066229354257057150949869952621841) (13183284665969134001421534647625894905303719140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13183284665969134001421534647625894905303719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13183284665969134001421534647625894905303719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7424191191428066229354257057150949869952621841 : Int) * 13183284665969134001421534647625894905303719140625 = (7424191191428066229354257057150949869952621841 : Int) * 13183284665969134001421534647625894905303719140625 := rfl
  have hBridge19 : (q11EdgeS004G025082P07LogP1 * (q11EdgeS004G025082P07LogY ^ 2)) = q11EdgeS004G025082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 1 q11EdgeS004G025082P07LogP1 q11EdgeS004G025082P07LogP2 q11EdgeS004G025082P07LogP1_exact hBridge19
theorem q11EdgeS004G025082P07LogP3_exact : (q11EdgeS004G025082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P07LogP3 := by
  have hBridge1 : q11EdgeS004G025082P07LogP3 = N3.frac (639696126946152882391589694900795801380339674486095603093418524912889) (47866915717014766206174152517991450865819830631848649563188302385009765625) := rfl
  have hBridge2 : q11EdgeS004G025082P07LogP2 = N3.frac (7424191191428066229354257057150949869952621841) (13183284665969134001421534647625894905303719140625) := rfl
  have hBridge3 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt4 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge8 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge10 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge9.trans hBridge8
  have hInt11 : (13183284665969134001421534647625894905303719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47866915717014766206174152517991450865819830631848649563188302385009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7424191191428066229354257057150949869952621841 : Int) * (86163746386911857799529 : Int) * (47866915717014766206174152517991450865819830631848649563188302385009765625 : Int) = (639696126946152882391589694900795801380339674486095603093418524912889 : Int) * 13183284665969134001421534647625894905303719140625 * 3630879324071392764555625 := rfl
  have hBridge15 : (q11EdgeS004G025082P07LogP2 * (q11EdgeS004G025082P07LogY ^ 2)) = N3.frac (639696126946152882391589694900795801380339674486095603093418524912889) (47866915717014766206174152517991450865819830631848649563188302385009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47866915717014766206174152517991450865819830631848649563188302385009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47866915717014766206174152517991450865819830631848649563188302385009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (639696126946152882391589694900795801380339674486095603093418524912889 : Int) * 47866915717014766206174152517991450865819830631848649563188302385009765625 = (639696126946152882391589694900795801380339674486095603093418524912889 : Int) * 47866915717014766206174152517991450865819830631848649563188302385009765625 := rfl
  have hBridge19 : (q11EdgeS004G025082P07LogP2 * (q11EdgeS004G025082P07LogY ^ 2)) = q11EdgeS004G025082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 2 q11EdgeS004G025082P07LogP2 q11EdgeS004G025082P07LogP3 q11EdgeS004G025082P07LogP2_exact hBridge19
theorem q11EdgeS004G025082P07LogP4_exact : (q11EdgeS004G025082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P07LogP4 := by
  have hBridge1 : q11EdgeS004G025082P07LogP4 = N3.frac (55118614846878089539456162420812902569797688570351375104670498126891877320118466029950229281) (173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625) := rfl
  have hBridge2 : q11EdgeS004G025082P07LogP3 = N3.frac (639696126946152882391589694900795801380339674486095603093418524912889) (47866915717014766206174152517991450865819830631848649563188302385009765625) := rfl
  have hBridge3 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt4 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge8 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge10 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge9.trans hBridge8
  have hInt11 : (47866915717014766206174152517991450865819830631848649563188302385009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (639696126946152882391589694900795801380339674486095603093418524912889 : Int) * (86163746386911857799529 : Int) * (173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625 : Int) = (55118614846878089539456162420812902569797688570351375104670498126891877320118466029950229281 : Int) * 47866915717014766206174152517991450865819830631848649563188302385009765625 * 3630879324071392764555625 := rfl
  have hBridge15 : (q11EdgeS004G025082P07LogP3 * (q11EdgeS004G025082P07LogY ^ 2)) = N3.frac (55118614846878089539456162420812902569797688570351375104670498126891877320118466029950229281) (173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55118614846878089539456162420812902569797688570351375104670498126891877320118466029950229281 : Int) * 173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625 = (55118614846878089539456162420812902569797688570351375104670498126891877320118466029950229281 : Int) * 173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625 := rfl
  have hBridge19 : (q11EdgeS004G025082P07LogP3 * (q11EdgeS004G025082P07LogY ^ 2)) = q11EdgeS004G025082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 3 q11EdgeS004G025082P07LogP3 q11EdgeS004G025082P07LogP4 q11EdgeS004G025082P07LogP3_exact hBridge19
theorem q11EdgeS004G025082P07LogP5_exact : (q11EdgeS004G025082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P07LogP5 := by
  have hBridge1 : q11EdgeS004G025082P07LogP5 = N3.frac (4749226350864278269785261043194518674268976976353473993059654043515083876326704785953214881926304481147561683808649) (631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625) := rfl
  have hBridge2 : q11EdgeS004G025082P07LogP4 = N3.frac (55118614846878089539456162420812902569797688570351375104670498126891877320118466029950229281) (173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625) := rfl
  have hBridge3 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt4 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge8 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge10 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge9.trans hBridge8
  have hInt11 : (173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55118614846878089539456162420812902569797688570351375104670498126891877320118466029950229281 : Int) * (86163746386911857799529 : Int) * (631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625 : Int) = (4749226350864278269785261043194518674268976976353473993059654043515083876326704785953214881926304481147561683808649 : Int) * 173798994583976901064480432554336593044389604248851188318442723565196157019178577347631988525390625 * 3630879324071392764555625 := rfl
  have hBridge15 : (q11EdgeS004G025082P07LogP4 * (q11EdgeS004G025082P07LogY ^ 2)) = N3.frac (4749226350864278269785261043194518674268976976353473993059654043515083876326704785953214881926304481147561683808649) (631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4749226350864278269785261043194518674268976976353473993059654043515083876326704785953214881926304481147561683808649 : Int) * 631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625 = (4749226350864278269785261043194518674268976976353473993059654043515083876326704785953214881926304481147561683808649 : Int) * 631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625 := rfl
  have hBridge19 : (q11EdgeS004G025082P07LogP4 * (q11EdgeS004G025082P07LogY ^ 2)) = q11EdgeS004G025082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 4 q11EdgeS004G025082P07LogP4 q11EdgeS004G025082P07LogP5 q11EdgeS004G025082P07LogP4_exact hBridge19
theorem q11EdgeS004G025082P07LogP6_exact : (q11EdgeS004G025082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P07LogP6 := by
  have hBridge1 : q11EdgeS004G025082P07LogP6 = N3.frac (409211134829908543834472362477035417857257276957227059886366397836139200239481652051752358949277925926790438722901622651034062745038326321) (2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625) := rfl
  have hBridge2 : q11EdgeS004G025082P07LogP5 = N3.frac (4749226350864278269785261043194518674268976976353473993059654043515083876326704785953214881926304481147561683808649) (631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625) := rfl
  have hBridge3 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hInt4 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge8 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge10 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge9.trans hBridge8
  have hInt11 : (631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4749226350864278269785261043194518674268976976353473993059654043515083876326704785953214881926304481147561683808649 : Int) * (86163746386911857799529 : Int) * (2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625 : Int) = (409211134829908543834472362477035417857257276957227059886366397836139200239481652051752358949277925926790438722901622651034062745038326321 : Int) * 631043175979357702468953800808987208179398038169481748468744616890624372245634994087941021888062402890359444522857666015625 * 3630879324071392764555625 := rfl
  have hBridge15 : (q11EdgeS004G025082P07LogP5 * (q11EdgeS004G025082P07LogY ^ 2)) = N3.frac (409211134829908543834472362477035417857257276957227059886366397836139200239481652051752358949277925926790438722901622651034062745038326321) (2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409211134829908543834472362477035417857257276957227059886366397836139200239481652051752358949277925926790438722901622651034062745038326321 : Int) * 2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625 = (409211134829908543834472362477035417857257276957227059886366397836139200239481652051752358949277925926790438722901622651034062745038326321 : Int) * 2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625 := rfl
  have hBridge19 : (q11EdgeS004G025082P07LogP5 * (q11EdgeS004G025082P07LogY ^ 2)) = q11EdgeS004G025082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07LogY ^ 2) 5 q11EdgeS004G025082P07LogP5 q11EdgeS004G025082P07LogP6 q11EdgeS004G025082P07LogP5_exact hBridge19
def q11EdgeS004G025082P07LogPositive : QI := ⟨((210324771823 : Rat) / 549755813888), ((420649543773 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082P07LogPositive_exact : logPos q11EdgeS004G025082P07LogArgument q11EdgeS004G025082P07LogK = q11EdgeS004G025082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082P07LogArgument q11EdgeS004G025082P07LogK q11EdgeS004G025082P07LogDown q11EdgeS004G025082P07LogUp q11EdgeS004G025082P07LogY q11EdgeS004G025082P07LogH0 q11EdgeS004G025082P07LogP6 q11EdgeS004G025082P07LogPositive
    q11EdgeS004G025082P07LogDown_exact q11EdgeS004G025082P07LogUp_exact q11EdgeS004G025082P07LogY_exact q11EdgeS004G025082P07LogH0_exact q11EdgeS004G025082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P07LogDown = N3.frac (805975009299) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082P07LogUp = N3.frac (201493752325) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G025082P07LogY = N3.frac (-293536618477) (1905486637075) := rfl
  have hBridge7 : q11EdgeS004G025082P07LogH0 = N3.frac (62974613017299108157787121946773470321779447463389577597928202091738457835318107623889365568181464804457783545893685471339716) (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875) := rfl
  have hBridge8 : q11EdgeS004G025082P07LogP6 = N3.frac (409211134829908543834472362477035417857257276957227059886366397836139200239481652051752358949277925926790438722901622651034062745038326321) (2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (805975009299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805975009298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1905486637075 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1905486637074 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-293536618477 : Int) * 1 < (0 : Int) * 1905486637075 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293536618476 rfl
  have hBridge16 : q11EdgeS004G025082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082P07LogY) = N3.frac (293536618477) (1905486637075) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-293536618477) (1905486637075))
  have hInt18 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-293536618477 : Int) * (62974613017299108157787121946773470321779447463389577597928202091738457835318107623889365568181464804457783545893685471339716 : Int) * (119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625 : Int) = (-18485354954995646112304716731473917658989456093800851864581236763041185051274122653523237711644862965009127817564042972204084133549532532 : Int) * 1905486637075 * 62473274421956412544426426280089733609760405778778693098405717072171812852317864414706161166918177886145585007762908935546875 := rfl
  have hBridge22 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0) = N3.frac (-18485354954995646112304716731473917658989456093800851864581236763041185051274122653523237711644862965009127817564042972204084133549532532) (119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18485354954995646112304716731473917658989456093800851864581236763041185051274122653523237711644862965009127817564042972204084133549532532 : Int) * (119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625 : Int) = (-36970709909991292224609433462947835317978912187601703729162473526082370102548245307046475423289725930018255635128085944408168267099065064 : Int) * 1 * 119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0)) = N3.frac (-36970709909991292224609433462947835317978912187601703729162473526082370102548245307046475423289725930018255635128085944408168267099065064) (119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4365930289715111437953677189382015476763629545060478501889428858078215321682962926670519729787965801065612693537283619907729962475464164146129786968231201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (293536618477 : Int) * (409211134829908543834472362477035417857257276957227059886366397836139200239481652051752358949277925926790438722901622651034062745038326321 : Int) * (4365930289715111437953677189382015476763629545060478501889428858078215321682962926670519729787965801065612693537283619907729962475464164146129786968231201171875 : Int) = (120118452761107070520342144505022396125582002151825482925724764295459590783360632730556896448178951137410151644535820730520806985521594518030004033117 : Int) * 1905486637075 * 2291241620259795249581796225246044987021431507962798239656308327133123944940044536665001230096839933288049449879547967234977709755957126617431640625 := rfl
  have hBridge32 : ((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) = N3.frac (120118452761107070520342144505022396125582002151825482925724764295459590783360632730556896448178951137410151644535820730520806985521594518030004033117) (4365930289715111437953677189382015476763629545060478501889428858078215321682962926670519729787965801065612693537283619907729962475464164146129786968231201171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1905486637075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-293536618477 : Int) * (-293536618477 : Int) * (3630879324071392764555625 : Int) = (86163746386911857799529 : Int) * 1905486637075 * 1905486637075 := rfl
  have hBridge37 : (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) = N3.frac (86163746386911857799529) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082P07LogY ^ 2) = (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogY) := pow_two q11EdgeS004G025082P07LogY
  have hBridge39 : (q11EdgeS004G025082P07LogY ^ 2) = N3.frac (86163746386911857799529) (3630879324071392764555625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3630879324071392764555625 - (86163746386911857799529 : Int) * 1) * (3630879324071392764555625 : Int) = (3544715577684480906756096 : Int) * 1 * 3630879324071392764555625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2)) = N3.frac (3544715577684480906756096) (3630879324071392764555625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4365930289715111437953677189382015476763629545060478501889428858078215321682962926670519729787965801065612693537283619907729962475464164146129786968231201171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3630879324071392764555625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4262323180623938383100364753939296776597533591218953663945716959403406395301848491471441967713085440486019288857992101016175911278823342080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3544715577684480906756096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (120118452761107070520342144505022396125582002151825482925724764295459590783360632730556896448178951137410151644535820730520806985521594518030004033117 : Int) * 3630879324071392764555625 * (4262323180623938383100364753939296776597533591218953663945716959403406395301848491471441967713085440486019288857992101016175911278823342080000000000000000000000 : Int) = (120118452761107070520342144505022396125582002151825482925724764295459590783360632730556896448178951137410151644535820730520806985521594518030004033117 : Int) * 4365930289715111437953677189382015476763629545060478501889428858078215321682962926670519729787965801065612693537283619907729962475464164146129786968231201171875 * (3544715577684480906756096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2))) = N3.frac (120118452761107070520342144505022396125582002151825482925724764295459590783360632730556896448178951137410151644535820730520806985521594518030004033117) (4262323180623938383100364753939296776597533591218953663945716959403406395301848491471441967713085440486019288857992101016175911278823342080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4262323180623938383100364753939296776597533591218953663945716959403406395301848491471441967713085440486019288857992101016175911278823342080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2131161590311969191550182376969648388298766795609476831972858479701703197650924245735720983856542720243009644428996050508087955639411671040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (120118452761107070520342144505022396125582002151825482925724764295459590783360632730556896448178951137410151644535820730520806985521594518030004033117 : Int) * (2131161590311969191550182376969648388298766795609476831972858479701703197650924245735720983856542720243009644428996050508087955639411671040000000000000000000000 : Int) = (120118452761107070520342144505022396125582002151825482925724764295459590783360632730556896448178951137410151644535820730520806985521594518030004033117 : Int) * 1 * 4262323180623938383100364753939296776597533591218953663945716959403406395301848491471441967713085440486019288857992101016175911278823342080000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2)))) = N3.frac (120118452761107070520342144505022396125582002151825482925724764295459590783360632730556896448178951137410151644535820730520806985521594518030004033117) (2131161590311969191550182376969648388298766795609476831972858479701703197650924245735720983856542720243009644428996050508087955639411671040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G025082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G025082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G025082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((201493752325 : Int) * 1099511627776 - (805975009299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G025082P07LogUp - q11EdgeS004G025082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (805975009299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (805975009299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (805975009299 : Int) = (1 : Int) * 1099511627776 * (805975009299 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082P07LogUp - q11EdgeS004G025082P07LogDown) / q11EdgeS004G025082P07LogDown) = N3.frac (1) (805975009299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2131161590311969191550182376969648388298766795609476831972858479701703197650924245735720983856542720243009644428996050508087955639411671040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36970709909991292224609433462947835317978912187601703729162473526082370102548245307046475423289725930018255635128085944408168267099065064 : Int) * 2131161590311969191550182376969648388298766795609476831972858479701703197650924245735720983856542720243009644428996050508087955639411671040000000000000000000000 - (120118452761107070520342144505022396125582002151825482925724764295459590783360632730556896448178951137410151644535820730520806985521594518030004033117 : Int) * 119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625) * (4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000 : Int) = (-1456118348442040001913762950382224282230984206384023914468992160179171141124683960117850068200741815005029466179244683260129370144871624856869267593446038679859 : Int) * 119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625 * 2131161590311969191550182376969648388298766795609476831972858479701703197650924245735720983856542720243009644428996050508087955639411671040000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2))))) = N3.frac (-1456118348442040001913762950382224282230984206384023914468992160179171141124683960117850068200741815005029466179244683260129370144871624856869267593446038679859) (4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1456118348442040001913762950382224282230984206384023914468992160179171141124683960117850068200741815005029466179244683260129370144871624856869267593446038679859 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000) * (4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000 : Int) = (1793740676371219541330687317145138983339963901223561968052676385566716398620051027513101572834566413437396089206002217068112400205188622591585744331288361324237 : Int) * 4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2))))) + ((q11EdgeS004G025082P07LogK : Rat) * L2.lo)) = N3.frac (1793740676371219541330687317145138983339963901223561968052676385566716398620051027513101572834566413437396089206002217068112400205188622591585744331288361324237) (4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2131161590311969191550182376969648388298766795609476831972858479701703197650924245735720983856542720243009644428996050508087955639411671040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7814259164477220369017335382222044090428811583901415050567147758906245058053388901030976940807323307557702029572985518529655837344509460480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36970709909991292224609433462947835317978912187601703729162473526082370102548245307046475423289725930018255635128085944408168267099065064 : Int) * 2131161590311969191550182376969648388298766795609476831972858479701703197650924245735720983856542720243009644428996050508087955639411671040000000000000000000000 + (120118452761107070520342144505022396125582002151825482925724764295459590783360632730556896448178951137410151644535820730520806985521594518030004033117 : Int) * 119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625) * (7814259164477220369017335382222044090428811583901415050567147758906245058053388901030976940807323307557702029572985518529655837344509460480000000000000000000000 : Int) = (-2426863913189198016274819733487864744014809439052438508334933392176636963707769601118438806977152451055070135291066693373619598217633456867623752856856701556907 : Int) * 119041989585357339081510455047208588525294956003892408312744621867806582738569431082524256216233876521958183010300683116514682769775390625 * 2131161590311969191550182376969648388298766795609476831972858479701703197650924245735720983856542720243009644428996050508087955639411671040000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2))))) = N3.frac (-2426863913189198016274819733487864744014809439052438508334933392176636963707769601118438806977152451055070135291066693373619598217633456867623752856856701556907) (7814259164477220369017335382222044090428811583901415050567147758906245058053388901030976940807323307557702029572985518529655837344509460480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7814259164477220369017335382222044090428811583901415050567147758906245058053388901030976940807323307557702029572985518529655837344509460480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (805975009299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2426863913189198016274819733487864744014809439052438508334933392176636963707769601118438806977152451055070135291066693373619598217633456867623752856856701556907 : Int) * 805975009299 + (1 : Int) * 7814259164477220369017335382222044090428811583901415050567147758906245058053388901030976940807323307557702029572985518529655837344509460480000000000000000000000) * (23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000 : Int) = (-7280591739538507815103861447755118778450268586025214535576719721850818741595295109738069198925426132112029295604095006518934569793201744042871258570570104670721 : Int) * 7814259164477220369017335382222044090428811583901415050567147758906245058053388901030976940807323307557702029572985518529655837344509460480000000000000000000000 * 805975009299 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2))))) + ((q11EdgeS004G025082P07LogUp - q11EdgeS004G025082P07LogDown) / q11EdgeS004G025082P07LogDown)) = N3.frac (-7280591739538507815103861447755118778450268586025214535576719721850818741595295109738069198925426132112029295604095006518934569793201744042871258570570104670721) (23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7280591739538507815103861447755118778450268586025214535576719721850818741595295109738069198925426132112029295604095006518934569793201744042871258570570104670721 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000) * (23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000 : Int) = (8968703384527789901141832667375129210511523958159381009302909441630323202280081271693407741425275176803191412144561465044947388045818449754992768565135423731199 : Int) * 23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2))))) + ((q11EdgeS004G025082P07LogUp - q11EdgeS004G025082P07LogDown) / q11EdgeS004G025082P07LogDown)) + ((q11EdgeS004G025082P07LogK : Rat) * L2.hi)) = N3.frac (8968703384527789901141832667375129210511523958159381009302909441630323202280081271693407741425275176803191412144561465044947388045818449754992768565135423731199) (23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (420649543646 : Int) * 4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000 ≤ (1793740676371219541330687317145138983339963901223561968052676385566716398620051027513101572834566413437396089206002217068112400205188622591585744331288361324237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3593217292933413578351019969775004696448688813580290649558370232324294419646526077670117114373576582353388306465312475492553406004766124723430766855466791206912 rfl
  have hInt115 : (1793740676371219541330687317145138983339963901223561968052676385566716398620051027513101572834566413437396089206002217068112400205188622591585744331288361324237 : Int) * 1099511627776 < ((420649543646 : Int)+1) * 4688555498686332221410401229333226454257286950340849030340288655343747034832033340618586164484393984534621217743791311117793502406705676288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1095338205752918643059381259558221757808598136760558380781918423019452615185507262948469050110817402181232911278478835625240096401939551564569233144533208793087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2))))) + ((q11EdgeS004G025082P07LogK : Rat) * L2.lo))) = N3.frac (420649543646) 1099511627776 := root129_rdn_cert (420649543646 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((420649543773 : Int)-1) * 23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000 < (8968703384527789901141832667375129210511523958159381009302909441630323202280081271693407741425275176803191412144561465044947388045818449754992768565135423731199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1732755970647719680992028747406563005406707844368715314003223204589986789684126012825619873654990644986440420865686941103733740135374956480893628570111966183423 rfl
  have hInt119 : (8968703384527789901141832667375129210511523958159381009302909441630323202280081271693407741425275176803191412144561465044947388045818449754992768565135423731199 : Int) * 1099511627776 ≤ (420649543773 : Int) * 23442777493431661107052006146666132271286434751704245151701443276718735174160166703092930822421969922673106088718956555588967512033528381440000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21710021522783941426059977399259569265879726907335529837698220072128748384476040690267310948766979277686665667853269614485233771898153424959106371429888033816576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2))))) + ((q11EdgeS004G025082P07LogUp - q11EdgeS004G025082P07LogDown) / q11EdgeS004G025082P07LogDown)) + ((q11EdgeS004G025082P07LogK : Rat) * L2.hi))) = N3.frac (420649543773) 1099511627776 := root129_rup_cert (420649543773 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082P07LogPositive.lo = N3.frac (210324771823) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G025082P07LogPositive.hi = N3.frac (420649543773) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (420649543646 : Int) * 549755813888 = (210324771823 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2))))) + ((q11EdgeS004G025082P07LogK : Rat) * L2.lo))) = q11EdgeS004G025082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (420649543773 : Int) * 1099511627776 = (420649543773 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082P07LogY * q11EdgeS004G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P07LogY) * q11EdgeS004G025082P07LogP6) / ((1 : Rat) - (q11EdgeS004G025082P07LogY ^ 2))))) + ((q11EdgeS004G025082P07LogUp - q11EdgeS004G025082P07LogDown) / q11EdgeS004G025082P07LogDown)) + ((q11EdgeS004G025082P07LogK : Rat) * L2.hi))) = q11EdgeS004G025082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082P07LogValue : QI := ⟨((210324771823 : Rat) / 549755813888), ((420649543773 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082P07LogValue_exact : logI q11EdgeS004G025082P07LogArgument = q11EdgeS004G025082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082P07LogArgument q11EdgeS004G025082P07LogK q11EdgeS004G025082P07LogPositive q11EdgeS004G025082P07LogValue q11EdgeS004G025082P07LogK_exact q11EdgeS004G025082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P07LogArgument = N3.frac (811040491774353682644638135589763846472729) (553210981118201888623021014964270031640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (553210981118201888623021014964270031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553210981118201888623021014964270031640624 rfl
  have hInt7 : (0 : Int) * 553210981118201888623021014964270031640625 < (811040491774353682644638135589763846472729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811040491774353682644638135589763846472728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P07LogPositive.lo = N3.frac (210324771823) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G025082P07LogPositive.hi = N3.frac (420649543773) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G025082P07LogValue.lo = N3.frac (210324771823) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G025082P07LogValue.hi = N3.frac (420649543773) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (210324771823 : Int) * 549755813888 = (210324771823 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G025082P07LogPositive.lo = q11EdgeS004G025082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (420649543773 : Int) * 1099511627776 = (420649543773 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G025082P07LogPositive.hi = q11EdgeS004G025082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082P07AtanMagnitude : Rat := ((649404778586018825723 : Rat) / 623950258693750000000)
def q11EdgeS004G025082P07AtanReduced : Rat := ((623950258693750000000 : Rat) / 649404778586018825723)
def q11EdgeS004G025082P07AtanRatio : Rat := ((547586699016943522831 : Rat) / 4469469890425325302892)
def q11EdgeS004G025082P07AtanDown : Rat := ((67354513795 : Rat) / 549755813888)
def q11EdgeS004G025082P07AtanUp : Rat := ((134709027591 : Rat) / 1099511627776)
def q11EdgeS004G025082P07AtanIndex : Nat := 3
theorem q11EdgeS004G025082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082P07AtanArgument = q11EdgeS004G025082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082P07AtanArgument = N3.frac (649404778586018825723) (623950258693750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (623950258693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623950258693749999999 rfl
  have hInt5 : (0 : Int) * 623950258693750000000 ≤ (649404778586018825723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 649404778586018825723 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082P07AtanMagnitude = N3.frac (649404778586018825723) (623950258693750000000) := rfl
  have hInt8 : (623950258693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (623950258693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (649404778586018825723 : Int) * 623950258693750000000 = (649404778586018825723 : Int) * 623950258693750000000 := rfl
  have hBridge11 : q11EdgeS004G025082P07AtanArgument = q11EdgeS004G025082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082P07AtanMagnitude = q11EdgeS004G025082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G025082P07AtanMagnitude = N3.frac (649404778586018825723) (623950258693750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (623950258693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623950258693749999999 rfl
  have hInt5 : (1 : Int) * 623950258693750000000 < (649404778586018825723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25454519892268825722 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (623950258693750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (649404778586018825723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (649404778586018825723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 623950258693750000000 * (649404778586018825723 : Int) = (623950258693750000000 : Int) * 1 * (649404778586018825723 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082P07AtanMagnitude) = N3.frac (623950258693750000000) (649404778586018825723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082P07AtanReduced = N3.frac (623950258693750000000) (649404778586018825723) := rfl
  have hInt14 : (649404778586018825723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (649404778586018825723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (623950258693750000000 : Int) * 649404778586018825723 = (623950258693750000000 : Int) * 649404778586018825723 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082P07AtanMagnitude) = q11EdgeS004G025082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082P07AtanIndex_exact : atIdx q11EdgeS004G025082P07AtanReduced = q11EdgeS004G025082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G025082P07AtanReduced = N3.frac (623950258693750000000) (649404778586018825723) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (649404778586018825723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649404778586018825722 rfl
  have hInt12 : (1 : Int) * 649404778586018825723 ≤ (623950258693750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4342197290963981174277 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (649404778586018825723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649404778586018825722 rfl
  have hInt24 : (3 : Int) * 649404778586018825723 ≤ (623950258693750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3043387733791943522831 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (649404778586018825723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649404778586018825722 rfl
  have hInt36 : (5 : Int) * 649404778586018825723 ≤ (623950258693750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1744578176619905871385 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G025082P07AtanIndex]
theorem q11EdgeS004G025082P07AtanRatio_exact : (q11EdgeS004G025082P07AtanReduced - (q11EdgeS004G025082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082P07AtanReduced * ((q11EdgeS004G025082P07AtanIndex : Rat) / 4)) = q11EdgeS004G025082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G025082P07AtanReduced = N3.frac (623950258693750000000) (649404778586018825723) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G025082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G025082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G025082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (649404778586018825723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2597619114344075302892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((623950258693750000000 : Int) * 4 - (3 : Int) * 649404778586018825723) * (2597619114344075302892 : Int) = (547586699016943522831 : Int) * 649404778586018825723 * 4 := rfl
  have hBridge16 : (q11EdgeS004G025082P07AtanReduced - ((q11EdgeS004G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (547586699016943522831) (2597619114344075302892) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (649404778586018825723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649404778586018825723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (623950258693750000000 : Int) * (3 : Int) * (649404778586018825723 : Int) = (467962694020312500000 : Int) * 649404778586018825723 * 4 := rfl
  have hBridge22 : (q11EdgeS004G025082P07AtanReduced * ((q11EdgeS004G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (467962694020312500000) (649404778586018825723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (649404778586018825723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (649404778586018825723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 649404778586018825723 + (467962694020312500000 : Int) * 1) * (649404778586018825723 : Int) = (1117367472606331325723 : Int) * 1 * 649404778586018825723 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082P07AtanReduced * ((q11EdgeS004G025082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1117367472606331325723) (649404778586018825723) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2597619114344075302892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (649404778586018825723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4469469890425325302892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1117367472606331325723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (547586699016943522831 : Int) * 649404778586018825723 * (4469469890425325302892 : Int) = (547586699016943522831 : Int) * 2597619114344075302892 * (1117367472606331325723 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P07AtanReduced - ((q11EdgeS004G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P07AtanReduced * ((q11EdgeS004G025082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (547586699016943522831) (4469469890425325302892) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082P07AtanRatio = N3.frac (547586699016943522831) (4469469890425325302892) := rfl
  have hInt35 : (4469469890425325302892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4469469890425325302892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (547586699016943522831 : Int) * 4469469890425325302892 = (547586699016943522831 : Int) * 4469469890425325302892 := rfl
  have hBridge38 : ((q11EdgeS004G025082P07AtanReduced - ((q11EdgeS004G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P07AtanReduced * ((q11EdgeS004G025082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082P07AtanDown_exact : rdn q11EdgeS004G025082P07AtanRatio = q11EdgeS004G025082P07AtanDown := by
  have hBridge1 : q11EdgeS004G025082P07AtanRatio = N3.frac (547586699016943522831) (4469469890425325302892) := rfl
  have hInt2 : 0 < (4469469890425325302892 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (134709027590 : Int) * 4469469890425325302892 ≤ (547586699016943522831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2626728730169094963576 rfl
  have hInt4 : (547586699016943522831 : Int) * 1099511627776 < ((134709027590 : Int)+1) * 4469469890425325302892 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842741160256230339315 rfl
  have hBridge5 : (rdn q11EdgeS004G025082P07AtanRatio) = N3.frac (134709027590) 1099511627776 := root129_rdn_cert (134709027590 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134709027590 : Int) * 549755813888 = (67354513795 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082P07AtanRatio) = q11EdgeS004G025082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082P07AtanUp_exact : rup q11EdgeS004G025082P07AtanRatio = q11EdgeS004G025082P07AtanUp := by
  have hBridge1 : q11EdgeS004G025082P07AtanRatio = N3.frac (547586699016943522831) (4469469890425325302892) := rfl
  have hInt2 : 0 < (4469469890425325302892 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((134709027591 : Int)-1) * 4469469890425325302892 < (547586699016943522831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2626728730169094963575 rfl
  have hInt4 : (547586699016943522831 : Int) * 1099511627776 ≤ (134709027591 : Int) * 4469469890425325302892 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1842741160256230339316 rfl
  have hBridge5 : (rup q11EdgeS004G025082P07AtanRatio) = N3.frac (134709027591) 1099511627776 := root129_rup_cert (134709027591 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P07AtanUp = N3.frac (134709027591) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134709027591 : Int) * 1099511627776 = (134709027591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082P07AtanRatio) = q11EdgeS004G025082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082P07AtanH0 : Rat := ((1738891816982510125488849034955932729338486672027502429591176208229245916931343899169424090617601539249321783358445316457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G025082P07AtanH1 : Rat := ((1910219883550208011699707634657863167834776883614808298331202651118847169154383321926814830316191 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G025082P07AtanH2 : Rat := ((18928881563007747544286161196936906747756748592432013806246719996276528637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G025082P07AtanH3 : Rat := ((8938762326762218543117329756642652252409594425839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G025082P07AtanH4 : Rat := ((3283716329183182622723759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G025082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P07AtanP1 : Rat := ((4536630528560845302025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G025082P07AtanP2 : Rat := ((20581016552670254621618537891203513469100625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G025082P07AtanP3 : Rat := ((93368468001659963478431621041453902842712021181198895533241265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G025082P07AtanP4 : Rat := ((423578242341287011627620491995598381217297896788145358705452856240669121046646375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G025082P07AtanP5 : Rat := ((1921617985439626719016871849149113759523125909323709908883212648828976519859840237899154970519326605478515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G025082P07AtanP6 : Rat := ((8717670816977000493836978477543957608904218667946532977442439736734368959476137103308514533553716513349637733649216115351806640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G025082P07AtanH6_exact : hsum (-q11EdgeS004G025082P07AtanDown ^ 2) 6 0 = q11EdgeS004G025082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge8 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (-4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082P07AtanH5_exact : hsum (-q11EdgeS004G025082P07AtanDown ^ 2) 5 1 = q11EdgeS004G025082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge8 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (-4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4536630528560845302025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH6)) = q11EdgeS004G025082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P07AtanDown ^ 2) 5 0 q11EdgeS004G025082P07AtanH6 q11EdgeS004G025082P07AtanH5 q11EdgeS004G025082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_53a24884a0593281 : q11EdgeS004G025082P07AtanH4 = N3.frac (3283716329183182622723759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanH4_exact : hsum (-q11EdgeS004G025082P07AtanDown ^ 2) 4 2 = q11EdgeS004G025082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge8 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (-4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P07AtanH4 = N3.frac (3283716329183182622723759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53a24884a0593281
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4536630528560845302025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4536630528560845302025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH5) = N3.frac (-4536630528560845302025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4536630528560845302025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3283716329183182622723759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH5)) = N3.frac (3283716329183182622723759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3283716329183182622723759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3283716329183182622723759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH5)) = q11EdgeS004G025082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P07AtanDown ^ 2) 4 1 q11EdgeS004G025082P07AtanH5 q11EdgeS004G025082P07AtanH4 q11EdgeS004G025082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2153106a906c72bb : q11EdgeS004G025082P07AtanH3 = N3.frac (8938762326762218543117329756642652252409594425839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanH3_exact : hsum (-q11EdgeS004G025082P07AtanDown ^ 2) 3 3 = q11EdgeS004G025082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge8 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (-4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P07AtanH3 = N3.frac (8938762326762218543117329756642652252409594425839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2153106a906c72bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P07AtanH4 = N3.frac (3283716329183182622723759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_53a24884a0593281
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4536630528560845302025 : Int) * (3283716329183182622723759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-14897007746106180466852877969906990244498311975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH4) = N3.frac (-14897007746106180466852877969906990244498311975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-14897007746106180466852877969906990244498311975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8938762326762218543117329756642652252409594425839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH4)) = N3.frac (8938762326762218543117329756642652252409594425839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8938762326762218543117329756642652252409594425839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8938762326762218543117329756642652252409594425839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH4)) = q11EdgeS004G025082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P07AtanDown ^ 2) 3 2 q11EdgeS004G025082P07AtanH4 q11EdgeS004G025082P07AtanH3 q11EdgeS004G025082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6834489b45d834fc : q11EdgeS004G025082P07AtanH2 = N3.frac (18928881563007747544286161196936906747756748592432013806246719996276528637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanH2_exact : hsum (-q11EdgeS004G025082P07AtanDown ^ 2) 2 4 = q11EdgeS004G025082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge8 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (-4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P07AtanH2 = N3.frac (18928881563007747544286161196936906747756748592432013806246719996276528637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6834489b45d834fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P07AtanH3 = N3.frac (8938762326762218543117329756642652252409594425839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2153106a906c72bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4536630528560845302025 : Int) * (8938762326762218543117329756642652252409594425839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-40551862059139054896596410659001561287545095684859544932759430419023975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH3) = N3.frac (-40551862059139054896596410659001561287545095684859544932759430419023975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-40551862059139054896596410659001561287545095684859544932759430419023975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18928881563007747544286161196936906747756748592432013806246719996276528637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH3)) = N3.frac (18928881563007747544286161196936906747756748592432013806246719996276528637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18928881563007747544286161196936906747756748592432013806246719996276528637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18928881563007747544286161196936906747756748592432013806246719996276528637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH3)) = q11EdgeS004G025082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P07AtanDown ^ 2) 2 3 q11EdgeS004G025082P07AtanH3 q11EdgeS004G025082P07AtanH2 q11EdgeS004G025082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dcf10349f9957a72 : q11EdgeS004G025082P07AtanH1 = N3.frac (1910219883550208011699707634657863167834776883614808298331202651118847169154383321926814830316191) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanH1_exact : hsum (-q11EdgeS004G025082P07AtanDown ^ 2) 1 5 = q11EdgeS004G025082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge8 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (-4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P07AtanH1 = N3.frac (1910219883550208011699707634657863167834776883614808298331202651118847169154383321926814830316191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dcf10349f9957a72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P07AtanH2 = N3.frac (18928881563007747544286161196936906747756748592432013806246719996276528637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6834489b45d834fc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4536630528560845302025 : Int) * (18928881563007747544286161196936906747756748592432013806246719996276528637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-17174668394050695461425233018568623076257275230452599550698174689483911530491549382967365317985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH2) = N3.frac (-17174668394050695461425233018568623076257275230452599550698174689483911530491549382967365317985) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-17174668394050695461425233018568623076257275230452599550698174689483911530491549382967365317985 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1910219883550208011699707634657863167834776883614808298331202651118847169154383321926814830316191 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH2)) = N3.frac (1910219883550208011699707634657863167834776883614808298331202651118847169154383321926814830316191) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1910219883550208011699707634657863167834776883614808298331202651118847169154383321926814830316191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1910219883550208011699707634657863167834776883614808298331202651118847169154383321926814830316191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH2)) = q11EdgeS004G025082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P07AtanDown ^ 2) 1 4 q11EdgeS004G025082P07AtanH2 q11EdgeS004G025082P07AtanH1 q11EdgeS004G025082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8831f1b2f5663381 : q11EdgeS004G025082P07AtanH0 = N3.frac (1738891816982510125488849034955932729338486672027502429591176208229245916931343899169424090617601539249321783358445316457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanH0_exact : hsum (-q11EdgeS004G025082P07AtanDown ^ 2) 0 6 = q11EdgeS004G025082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge8 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (-4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P07AtanH0 = N3.frac (1738891816982510125488849034955932729338486672027502429591176208229245916931343899169424090617601539249321783358445316457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8831f1b2f5663381
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P07AtanH1 = N3.frac (1910219883550208011699707634657863167834776883614808298331202651118847169154383321926814830316191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dcf10349f9957a72
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4536630528560845302025 : Int) * (1910219883550208011699707634657863167834776883614808298331202651118847169154383321926814830316191 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-8665961839977816534150951565636830144409924096181061025666500835860335078100385868021446319054239251733781267642586775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH1) = N3.frac (-8665961839977816534150951565636830144409924096181061025666500835860335078100385868021446319054239251733781267642586775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-8665961839977816534150951565636830144409924096181061025666500835860335078100385868021446319054239251733781267642586775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1738891816982510125488849034955932729338486672027502429591176208229245916931343899169424090617601539249321783358445316457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH1)) = N3.frac (1738891816982510125488849034955932729338486672027502429591176208229245916931343899169424090617601539249321783358445316457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1738891816982510125488849034955932729338486672027502429591176208229245916931343899169424090617601539249321783358445316457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1738891816982510125488849034955932729338486672027502429591176208229245916931343899169424090617601539249321783358445316457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P07AtanDown ^ 2)) * q11EdgeS004G025082P07AtanH1)) = q11EdgeS004G025082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P07AtanDown ^ 2) 0 5 q11EdgeS004G025082P07AtanH1 q11EdgeS004G025082P07AtanH0 q11EdgeS004G025082P07AtanH1_exact hBridge33
theorem q11EdgeS004G025082P07AtanP0_exact : (q11EdgeS004G025082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G025082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dbb1b681d1c31ae2 : q11EdgeS004G025082P07AtanP1 = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanP1_exact : (q11EdgeS004G025082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G025082P07AtanP1 = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dbb1b681d1c31ae2
  have hBridge2 : q11EdgeS004G025082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge10 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4536630528560845302025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P07AtanP0 * (q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4536630528560845302025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4536630528560845302025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P07AtanP0 * (q11EdgeS004G025082P07AtanDown ^ 2)) = q11EdgeS004G025082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07AtanDown ^ 2) 0 q11EdgeS004G025082P07AtanP0 q11EdgeS004G025082P07AtanP1 q11EdgeS004G025082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9286b8ab465353e5 : q11EdgeS004G025082P07AtanP2 = N3.frac (20581016552670254621618537891203513469100625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanP2_exact : (q11EdgeS004G025082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G025082P07AtanP2 = N3.frac (20581016552670254621618537891203513469100625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9286b8ab465353e5
  have hBridge2 : q11EdgeS004G025082P07AtanP1 = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dbb1b681d1c31ae2
  have hBridge3 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge10 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4536630528560845302025 : Int) * (4536630528560845302025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (20581016552670254621618537891203513469100625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P07AtanP1 * (q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (20581016552670254621618537891203513469100625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20581016552670254621618537891203513469100625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (20581016552670254621618537891203513469100625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P07AtanP1 * (q11EdgeS004G025082P07AtanDown ^ 2)) = q11EdgeS004G025082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07AtanDown ^ 2) 1 q11EdgeS004G025082P07AtanP1 q11EdgeS004G025082P07AtanP2 q11EdgeS004G025082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_02f8d77f1325fd06 : q11EdgeS004G025082P07AtanP3 = N3.frac (93368468001659963478431621041453902842712021181198895533241265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanP3_exact : (q11EdgeS004G025082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G025082P07AtanP3 = N3.frac (93368468001659963478431621041453902842712021181198895533241265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_02f8d77f1325fd06
  have hBridge2 : q11EdgeS004G025082P07AtanP2 = N3.frac (20581016552670254621618537891203513469100625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9286b8ab465353e5
  have hBridge3 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge10 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20581016552670254621618537891203513469100625 : Int) * (4536630528560845302025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (93368468001659963478431621041453902842712021181198895533241265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P07AtanP2 * (q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (93368468001659963478431621041453902842712021181198895533241265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93368468001659963478431621041453902842712021181198895533241265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (93368468001659963478431621041453902842712021181198895533241265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P07AtanP2 * (q11EdgeS004G025082P07AtanDown ^ 2)) = q11EdgeS004G025082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07AtanDown ^ 2) 2 q11EdgeS004G025082P07AtanP2 q11EdgeS004G025082P07AtanP3 q11EdgeS004G025082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_34be74c731eb445d : q11EdgeS004G025082P07AtanP4 = N3.frac (423578242341287011627620491995598381217297896788145358705452856240669121046646375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanP4_exact : (q11EdgeS004G025082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G025082P07AtanP4 = N3.frac (423578242341287011627620491995598381217297896788145358705452856240669121046646375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34be74c731eb445d
  have hBridge2 : q11EdgeS004G025082P07AtanP3 = N3.frac (93368468001659963478431621041453902842712021181198895533241265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_02f8d77f1325fd06
  have hBridge3 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge10 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93368468001659963478431621041453902842712021181198895533241265625 : Int) * (4536630528560845302025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (423578242341287011627620491995598381217297896788145358705452856240669121046646375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P07AtanP3 * (q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (423578242341287011627620491995598381217297896788145358705452856240669121046646375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (423578242341287011627620491995598381217297896788145358705452856240669121046646375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (423578242341287011627620491995598381217297896788145358705452856240669121046646375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P07AtanP3 * (q11EdgeS004G025082P07AtanDown ^ 2)) = q11EdgeS004G025082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07AtanDown ^ 2) 3 q11EdgeS004G025082P07AtanP3 q11EdgeS004G025082P07AtanP4 q11EdgeS004G025082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b5e875f72b4a9a2d : q11EdgeS004G025082P07AtanP5 = N3.frac (1921617985439626719016871849149113759523125909323709908883212648828976519859840237899154970519326605478515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanP5_exact : (q11EdgeS004G025082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G025082P07AtanP5 = N3.frac (1921617985439626719016871849149113759523125909323709908883212648828976519859840237899154970519326605478515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5e875f72b4a9a2d
  have hBridge2 : q11EdgeS004G025082P07AtanP4 = N3.frac (423578242341287011627620491995598381217297896788145358705452856240669121046646375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34be74c731eb445d
  have hBridge3 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge10 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (423578242341287011627620491995598381217297896788145358705452856240669121046646375390625 : Int) * (4536630528560845302025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1921617985439626719016871849149113759523125909323709908883212648828976519859840237899154970519326605478515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P07AtanP4 * (q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (1921617985439626719016871849149113759523125909323709908883212648828976519859840237899154970519326605478515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1921617985439626719016871849149113759523125909323709908883212648828976519859840237899154970519326605478515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1921617985439626719016871849149113759523125909323709908883212648828976519859840237899154970519326605478515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P07AtanP4 * (q11EdgeS004G025082P07AtanDown ^ 2)) = q11EdgeS004G025082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07AtanDown ^ 2) 4 q11EdgeS004G025082P07AtanP4 q11EdgeS004G025082P07AtanP5 q11EdgeS004G025082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2029c85337cdb76b : q11EdgeS004G025082P07AtanP6 = N3.frac (8717670816977000493836978477543957608904218667946532977442439736734368959476137103308514533553716513349637733649216115351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanP6_exact : (q11EdgeS004G025082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G025082P07AtanP6 = N3.frac (8717670816977000493836978477543957608904218667946532977442439736734368959476137103308514533553716513349637733649216115351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2029c85337cdb76b
  have hBridge2 : q11EdgeS004G025082P07AtanP5 = N3.frac (1921617985439626719016871849149113759523125909323709908883212648828976519859840237899154970519326605478515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b5e875f72b4a9a2d
  have hBridge3 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67354513795 : Int) * (67354513795 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4536630528560845302025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P07AtanDown ^ 2) = (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanDown) := pow_two q11EdgeS004G025082P07AtanDown
  have hBridge10 : (q11EdgeS004G025082P07AtanDown ^ 2) = N3.frac (4536630528560845302025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1921617985439626719016871849149113759523125909323709908883212648828976519859840237899154970519326605478515625 : Int) * (4536630528560845302025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8717670816977000493836978477543957608904218667946532977442439736734368959476137103308514533553716513349637733649216115351806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P07AtanP5 * (q11EdgeS004G025082P07AtanDown ^ 2)) = N3.frac (8717670816977000493836978477543957608904218667946532977442439736734368959476137103308514533553716513349637733649216115351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8717670816977000493836978477543957608904218667946532977442439736734368959476137103308514533553716513349637733649216115351806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8717670816977000493836978477543957608904218667946532977442439736734368959476137103308514533553716513349637733649216115351806640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P07AtanP5 * (q11EdgeS004G025082P07AtanDown ^ 2)) = q11EdgeS004G025082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P07AtanDown ^ 2) 5 q11EdgeS004G025082P07AtanP5 q11EdgeS004G025082P07AtanP6 q11EdgeS004G025082P07AtanP5_exact hBridge19
def q11EdgeS004G025082P07AtanSeries : QI := ⟨((460174218383152682341313330425990859914239191433863297634590924181448745290813467505592201675314915525895576626097840761487169279070947396882750777515316305 : Rat) / (9009 * 2 ^ 507)), ((460174218387399591214767590162935038061449114091136018241084633149384877404405505850621227991354690676403110915425568281662284697145673859066337581998271407 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G025082P07AtanShifted : QI := ⟨((1377682087813833439707356052658535624080742175628164830436325792930404073060958776344901477359013954223898382687751433353103805393318382552728967507468208728217237048524677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1377682087815858523667521542171561303638971322767975802756916114555453084463906333199498482819577336574257482534988795523705638116768943414882978138220465090545876984135803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G025082P07AtanPositive : QI := ⟨((1449633949593870105479569354784664093935422331276448825891494813993450376740280880253700485405506568636518497201077256040043045411030384637741994027137804458219372006604677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1449633949595895189448734470758424741177656857438085921491601654232025380174617283524062282544478676897810025106714297944462119997672226224908833718016367432491809764802683 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G025082P07AtanValue : QI := ⟨((27672839231 : Rat) / 34359738368), ((442765427697 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_83c9422ba815d9ba : q11EdgeS004G025082P07AtanSeries.lo = N3.frac (460174218383152682341313330425990859914239191433863297634590924181448745290813467505592201675314915525895576626097840761487169279070947396882750777515316305) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85a69aad8baf47b3 : q11EdgeS004G025082P07AtanSeries.hi = N3.frac (460174218387399591214767590162935038061449114091136018241084633149384877404405505850621227991354690676403110915425568281662284697145673859066337581998271407) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanSeries_exact : atser q11EdgeS004G025082P07AtanRatio = q11EdgeS004G025082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082P07AtanRatio q11EdgeS004G025082P07AtanDown q11EdgeS004G025082P07AtanUp q11EdgeS004G025082P07AtanH0 q11EdgeS004G025082P07AtanP6 q11EdgeS004G025082P07AtanSeries
    q11EdgeS004G025082P07AtanDown_exact q11EdgeS004G025082P07AtanUp_exact q11EdgeS004G025082P07AtanH0_exact q11EdgeS004G025082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P07AtanDown = N3.frac (67354513795) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082P07AtanUp = N3.frac (134709027591) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082P07AtanH0 = N3.frac (1738891816982510125488849034955932729338486672027502429591176208229245916931343899169424090617601539249321783358445316457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8831f1b2f5663381
  have hBridge7 : q11EdgeS004G025082P07AtanP6 = N3.frac (8717670816977000493836978477543957608904218667946532977442439736734368959476137103308514533553716513349637733649216115351806640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2029c85337cdb76b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (67354513795 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67354513795 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G025082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (67354513795 : Int) * (1738891816982510125488849034955932729338486672027502429591176208229245916931343899169424090617601539249321783358445316457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (117122212874961093520965863443611808235321101775500053013294894127452536634399626724496063953708572945181678001610406497056147024315 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanH0) = N3.frac (117122212874961093520965863443611808235321101775500053013294894127452536634399626724496063953708572945181678001610406497056147024315) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67354513795 : Int) * (8717670816977000493836978477543957608904218667946532977442439736734368959476137103308514533553716513349637733649216115351806640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (587174479302346299959864579346852590487834411103901279751569231066331222331655272498104682291201789271927476389328662532399571654149169921875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanP6) = N3.frac (587174479302346299959864579346852590487834411103901279751569231066331222331655272498104682291201789271927476389328662532399571654149169921875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (587174479302346299959864579346852590487834411103901279751569231066331222331655272498104682291201789271927476389328662532399571654149169921875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (587174479302346299959864579346852590487834411103901279751569231066331222331655272498104682291201789271927476389328662532399571654149169921875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanP6) / (13 : Rat)) = N3.frac (587174479302346299959864579346852590487834411103901279751569231066331222331655272498104682291201789271927476389328662532399571654149169921875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((117122212874961093520965863443611808235321101775500053013294894127452536634399626724496063953708572945181678001610406497056147024315 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (587174479302346299959864579346852590487834411103901279751569231066331222331655272498104682291201789271927476389328662532399571654149169921875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (460174218383152682341313330425990859914239191433863297634590924181448745290813467505592201675314915525895576626097840761487169279070947396882750777515316305 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanH0) - ((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanP6) / (13 : Rat))) = N3.frac (460174218383152682341313330425990859914239191433863297634590924181448745290813467505592201675314915525895576626097840761487169279070947396882750777515316305) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((117122212874961093520965863443611808235321101775500053013294894127452536634399626724496063953708572945181678001610406497056147024315 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (587174479302346299959864579346852590487834411103901279751569231066331222331655272498104682291201789271927476389328662532399571654149169921875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (460174218383966506169626382397735232221213929124279436128380931355184420245071402579743875882997288615551182306028732243762778805340853203195401527027035055 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanH0) + ((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanP6) / (13 : Rat))) = N3.frac (460174218383966506169626382397735232221213929124279436128380931355184420245071402579743875882997288615551182306028732243762778805340853203195401527027035055) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((134709027591 : Int) * 549755813888 - (67354513795 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G025082P07AtanUp - q11EdgeS004G025082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((460174218383966506169626382397735232221213929124279436128380931355184420245071402579743875882997288615551182306028732243762778805340853203195401527027035055 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (460174218387399591214767590162935038061449114091136018241084633149384877404405505850621227991354690676403110915425568281662284697145673859066337581998271407 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanH0) + ((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P07AtanUp - q11EdgeS004G025082P07AtanDown)) = N3.frac (460174218387399591214767590162935038061449114091136018241084633149384877404405505850621227991354690676403110915425568281662284697145673859066337581998271407) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G025082P07AtanSeries.lo = N3.frac (460174218383152682341313330425990859914239191433863297634590924181448745290813467505592201675314915525895576626097840761487169279070947396882750777515316305) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83c9422ba815d9ba
  have hBridge52 : q11EdgeS004G025082P07AtanSeries.hi = N3.frac (460174218387399591214767590162935038061449114091136018241084633149384877404405505850621227991354690676403110915425568281662284697145673859066337581998271407) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85a69aad8baf47b3
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (460174218383152682341313330425990859914239191433863297634590924181448745290813467505592201675314915525895576626097840761487169279070947396882750777515316305 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (460174218383152682341313330425990859914239191433863297634590924181448745290813467505592201675314915525895576626097840761487169279070947396882750777515316305 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanH0) - ((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanP6) / (13 : Rat))) = q11EdgeS004G025082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (460174218387399591214767590162935038061449114091136018241084633149384877404405505850621227991354690676403110915425568281662284697145673859066337581998271407 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (460174218387399591214767590162935038061449114091136018241084633149384877404405505850621227991354690676403110915425568281662284697145673859066337581998271407 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanH0) + ((q11EdgeS004G025082P07AtanDown * q11EdgeS004G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P07AtanUp - q11EdgeS004G025082P07AtanDown)) = q11EdgeS004G025082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aef49671895220a9 : q11EdgeS004G025082P07AtanShifted.lo = N3.frac (1377682087813833439707356052658535624080742175628164830436325792930404073060958776344901477359013954223898382687751433353103805393318382552728967507468208728217237048524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e202dbaa73840d62 : q11EdgeS004G025082P07AtanShifted.hi = N3.frac (1377682087815858523667521542171561303638971322767975802756916114555453084463906333199498482819577336574257482534988795523705638116768943414882978138220465090545876984135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanShifted_exact : atanS q11EdgeS004G025082P07AtanReduced = q11EdgeS004G025082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082P07AtanReduced q11EdgeS004G025082P07AtanRatio q11EdgeS004G025082P07AtanIndex q11EdgeS004G025082P07AtanSeries q11EdgeS004G025082P07AtanShifted
    q11EdgeS004G025082P07AtanIndex_exact q11EdgeS004G025082P07AtanRatio_exact q11EdgeS004G025082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082P07AtanSeries.lo = N3.frac (460174218383152682341313330425990859914239191433863297634590924181448745290813467505592201675314915525895576626097840761487169279070947396882750777515316305) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83c9422ba815d9ba
  have hBridge9 : q11EdgeS004G025082P07AtanSeries.hi = N3.frac (460174218387399591214767590162935038061449114091136018241084633149384877404405505850621227991354690676403110915425568281662284697145673859066337581998271407) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85a69aad8baf47b3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (460174218383152682341313330425990859914239191433863297634590924181448745290813467505592201675314915525895576626097840761487169279070947396882750777515316305 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1377682087813833439707356052658535624080742175628164830436325792930404073060958776344901477359013954223898382687751433353103805393318382552728967507468208728217237048524677 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G025082P07AtanSeries.lo) = N3.frac (1377682087813833439707356052658535624080742175628164830436325792930404073060958776344901477359013954223898382687751433353103805393318382552728967507468208728217237048524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (460174218387399591214767590162935038061449114091136018241084633149384877404405505850621227991354690676403110915425568281662284697145673859066337581998271407 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1377682087815858523667521542171561303638971322767975802756916114555453084463906333199498482819577336574257482534988795523705638116768943414882978138220465090545876984135803 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G025082P07AtanSeries.hi) = N3.frac (1377682087815858523667521542171561303638971322767975802756916114555453084463906333199498482819577336574257482534988795523705638116768943414882978138220465090545876984135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082P07AtanShifted.lo = N3.frac (1377682087813833439707356052658535624080742175628164830436325792930404073060958776344901477359013954223898382687751433353103805393318382552728967507468208728217237048524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aef49671895220a9
  have hBridge21 : q11EdgeS004G025082P07AtanShifted.hi = N3.frac (1377682087815858523667521542171561303638971322767975802756916114555453084463906333199498482819577336574257482534988795523705638116768943414882978138220465090545876984135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e202dbaa73840d62
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1377682087813833439707356052658535624080742175628164830436325792930404073060958776344901477359013954223898382687751433353103805393318382552728967507468208728217237048524677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1377682087813833439707356052658535624080742175628164830436325792930404073060958776344901477359013954223898382687751433353103805393318382552728967507468208728217237048524677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G025082P07AtanSeries.lo) = q11EdgeS004G025082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1377682087815858523667521542171561303638971322767975802756916114555453084463906333199498482819577336574257482534988795523705638116768943414882978138220465090545876984135803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1377682087815858523667521542171561303638971322767975802756916114555453084463906333199498482819577336574257482534988795523705638116768943414882978138220465090545876984135803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G025082P07AtanSeries.hi) = q11EdgeS004G025082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ca58caf08d6470b3 : q11EdgeS004G025082P07AtanPositive.lo = N3.frac (1449633949593870105479569354784664093935422331276448825891494813993450376740280880253700485405506568636518497201077256040043045411030384637741994027137804458219372006604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdb0ca66a9954183 : q11EdgeS004G025082P07AtanPositive.hi = N3.frac (1449633949595895189448734470758424741177656857438085921491601654232025380174617283524062282544478676897810025106714297944462119997672226224908833718016367432491809764802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P07AtanPositive_exact : atanP q11EdgeS004G025082P07AtanMagnitude = q11EdgeS004G025082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082P07AtanMagnitude q11EdgeS004G025082P07AtanReduced q11EdgeS004G025082P07AtanShifted q11EdgeS004G025082P07AtanPositive
    q11EdgeS004G025082P07AtanReduced_exact q11EdgeS004G025082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P07AtanMagnitude = N3.frac (649404778586018825723) (623950258693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (623950258693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623950258693749999999 rfl
  have hInt7 : (1 : Int) * 623950258693750000000 < (649404778586018825723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25454519892268825722 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082P07AtanShifted.lo = N3.frac (1377682087813833439707356052658535624080742175628164830436325792930404073060958776344901477359013954223898382687751433353103805393318382552728967507468208728217237048524677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aef49671895220a9
  have hBridge24 : q11EdgeS004G025082P07AtanShifted.hi = N3.frac (1377682087815858523667521542171561303638971322767975802756916114555453084463906333199498482819577336574257482534988795523705638116768943414882978138220465090545876984135803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e202dbaa73840d62
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1377682087815858523667521542171561303638971322767975802756916114555453084463906333199498482819577336574257482534988795523705638116768943414882978138220465090545876984135803 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1449633949593870105479569354784664093935422331276448825891494813993450376740280880253700485405506568636518497201077256040043045411030384637741994027137804458219372006604677 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P07AtanShifted.hi) = N3.frac (1449633949593870105479569354784664093935422331276448825891494813993450376740280880253700485405506568636518497201077256040043045411030384637741994027137804458219372006604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1377682087813833439707356052658535624080742175628164830436325792930404073060958776344901477359013954223898382687751433353103805393318382552728967507468208728217237048524677 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1449633949595895189448734470758424741177656857438085921491601654232025380174617283524062282544478676897810025106714297944462119997672226224908833718016367432491809764802683 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P07AtanShifted.lo) = N3.frac (1449633949595895189448734470758424741177656857438085921491601654232025380174617283524062282544478676897810025106714297944462119997672226224908833718016367432491809764802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082P07AtanPositive.lo = N3.frac (1449633949593870105479569354784664093935422331276448825891494813993450376740280880253700485405506568636518497201077256040043045411030384637741994027137804458219372006604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca58caf08d6470b3
  have hBridge46 : q11EdgeS004G025082P07AtanPositive.hi = N3.frac (1449633949595895189448734470758424741177656857438085921491601654232025380174617283524062282544478676897810025106714297944462119997672226224908833718016367432491809764802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdb0ca66a9954183
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1449633949593870105479569354784664093935422331276448825891494813993450376740280880253700485405506568636518497201077256040043045411030384637741994027137804458219372006604677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1449633949593870105479569354784664093935422331276448825891494813993450376740280880253700485405506568636518497201077256040043045411030384637741994027137804458219372006604677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P07AtanShifted.hi) = q11EdgeS004G025082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1449633949595895189448734470758424741177656857438085921491601654232025380174617283524062282544478676897810025106714297944462119997672226224908833718016367432491809764802683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1449633949595895189448734470758424741177656857438085921491601654232025380174617283524062282544478676897810025106714297944462119997672226224908833718016367432491809764802683 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P07AtanShifted.lo) = q11EdgeS004G025082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082P07AtanValue_exact : atanI q11EdgeS004G025082P07AtanArgument = q11EdgeS004G025082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082P07AtanArgument q11EdgeS004G025082P07AtanMagnitude q11EdgeS004G025082P07AtanPositive q11EdgeS004G025082P07AtanValue
    q11EdgeS004G025082P07AtanMagnitude_exact q11EdgeS004G025082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P07AtanArgument = N3.frac (649404778586018825723) (623950258693750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (623950258693750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 623950258693749999999 rfl
  have hInt7 : (0 : Int) * 623950258693750000000 ≤ (649404778586018825723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 649404778586018825723 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P07AtanPositive.lo = N3.frac (1449633949593870105479569354784664093935422331276448825891494813993450376740280880253700485405506568636518497201077256040043045411030384637741994027137804458219372006604677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca58caf08d6470b3
  have hBridge10 : q11EdgeS004G025082P07AtanPositive.hi = N3.frac (1449633949595895189448734470758424741177656857438085921491601654232025380174617283524062282544478676897810025106714297944462119997672226224908833718016367432491809764802683) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdb0ca66a9954183
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (885530855392 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1449633949593870105479569354784664093935422331276448825891494813993450376740280880253700485405506568636518497201077256040043045411030384637741994027137804458219372006604677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 685366942794030005400234764014969281876647452493301223739116960794192774222871982535833654192910433104421901996767139485566471187746004996975970832179497478395831204708352 rfl
  have hInt13 : (1449633949593870105479569354784664093935422331276448825891494813993450376740280880253700485405506568636518497201077256040043045411030384637741994027137804458219372006604677 : Int) * 1099511627776 < ((885530855392 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1114558349352963531400841040350255374026656270211897182538652322358765561458873199650651957487025513659026470641489005516999340837515317391783593685196502521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G025082P07AtanPositive.lo) = N3.frac (885530855392) 1099511627776 := root129_rdn_cert (885530855392 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((885530855394 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1449633949595895189448734470758424741177656857438085921491601654232025380174617283524062282544478676897810025106714297944462119997672226224908833718016367432491809764802683 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1112045021966856124624547513170353861503003998046502287688925890393243528709796189065270484348119465946085599927850700905126248178627983215749841700815546286329696782123007 rfl
  have hInt17 : (1449633949595895189448734470758424741177656857438085921491601654232025380174617283524062282544478676897810025106714297944462119997672226224908833718016367432491809764802683 : Int) * 1099511627776 ≤ (885530855394 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 687880270180137412176528291194870794400299724658696118588843392759714806971948993121215127331816480817362772710405444097439563846633339173009722816560453713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G025082P07AtanPositive.hi) = N3.frac (885530855394) 1099511627776 := root129_rup_cert (885530855394 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082P07AtanValue.lo = N3.frac (27672839231) (34359738368) := rfl
  have hBridge20 : q11EdgeS004G025082P07AtanValue.hi = N3.frac (442765427697) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (885530855392 : Int) * 34359738368 = (27672839231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082P07AtanPositive.lo) = q11EdgeS004G025082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (885530855394 : Int) * 549755813888 = (442765427697 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082P07AtanPositive.hi) = q11EdgeS004G025082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082P07 : EV := ⟨⟨((-8374430403 : Rat) / 274877906944), ((-16748860777 : Rat) / 549755813888)⟩, ⟨((210324771823 : Rat) / 1099511627776), ((420649543773 : Rat) / 2199023255552)⟩, ⟨((27672839231 : Rat) / 34359738368), ((442765427697 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G025082P07AtU_exact : edge q11EdgeS004G025082P07U q11EdgeS004G025082Y = q11EdgeS004G025082P07 := by
  refine q11Edge082_exact q11EdgeS004G025082P07U q11EdgeS004G025082Y q11EdgeS004G025082P07LogArgument q11EdgeS004G025082P07AtanArgument q11EdgeS004G025082P07LogValue q11EdgeS004G025082P07AtanValue q11EdgeS004G025082P07
    q11EdgeS004G025082P07LogArgument_exact q11EdgeS004G025082P07AtanArgument_exact q11EdgeS004G025082P07LogValue_exact q11EdgeS004G025082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P07U = N3.frac (649404778586018825723) (743781541259395525625) := rfl
  have hBridge5 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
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
  have hInt17 : 0 < (743781541259395525625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743781541259395525624 rfl
  have hInt18 : (0 : Int) * 743781541259395525625 ≤ (649404778586018825723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 649404778586018825723 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082P07LogValue.lo = N3.frac (210324771823) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G025082P07LogValue.hi = N3.frac (420649543773) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (210324771823 : Int) * (1099511627776 : Int) = (210324771823 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.lo) = N3.frac (210324771823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (420649543773 : Int) * (2199023255552 : Int) = (420649543773 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.hi) = N3.frac (420649543773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082P07AtanValue.lo = N3.frac (27672839231) (34359738368) := rfl
  have hBridge37 : q11EdgeS004G025082P07AtanValue.hi = N3.frac (442765427697) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((210324771823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-889186855953 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.lo) - (1 : Rat)) = N3.frac (-889186855953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (743781541259395525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (817796453139860079433754869760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (649404778586018825723 : Int) * (-889186855953 : Int) * (817796453139860079433754869760000 : Int) = (-577442193311756180607903412079019 : Int) * 743781541259395525625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.lo) - (1 : Rat))) = N3.frac (-577442193311756180607903412079019) (817796453139860079433754869760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (319451739507757843528810496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (27672839231 : Int) * (319451739507757843528810496 : Int) = (215830939962162547681328125 : Int) * 1190050466015032841 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082P07AtanValue.lo) = N3.frac (215830939962162547681328125) (319451739507757843528810496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (817796453139860079433754869760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (319451739507757843528810496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (817796453139860079433754869760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-577442193311756180607903412079019 : Int) * 319451739507757843528810496 + (215830939962162547681328125 : Int) * 817796453139860079433754869760000) * (817796453139860079433754869760000 : Int) = (-24914987008620058543703412079019 : Int) * 817796453139860079433754869760000 * 319451739507757843528810496 := rfl
  have hBridge57 : ((q11EdgeS004G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P07AtanValue.lo)) = N3.frac (-24914987008620058543703412079019) (817796453139860079433754869760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((420649543773 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1778373711779 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1778373711779) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (743781541259395525625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1635592906279720158867509739520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (649404778586018825723 : Int) * (-1778373711779 : Int) * (1635592906279720158867509739520000 : Int) = (-1154884386541037954335382433291217 : Int) * 743781541259395525625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1154884386541037954335382433291217) (1635592906279720158867509739520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (442765427697 : Int) * (5111227832124125496460967936 : Int) = (3453295039402400141134921875 : Int) * 1190050466015032841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082P07AtanValue.hi) = N3.frac (3453295039402400141134921875) (5111227832124125496460967936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1635592906279720158867509739520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1635592906279720158867509739520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1154884386541037954335382433291217 : Int) * 5111227832124125496460967936 + (3453295039402400141134921875 : Int) * 1635592906279720158867509739520000) * (1635592906279720158867509739520000 : Int) = (-49829973932269909172207433291217 : Int) * 1635592906279720158867509739520000 * 5111227832124125496460967936 := rfl
  have hBridge77 : ((q11EdgeS004G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P07AtanValue.hi)) = N3.frac (-49829973932269909172207433291217) (1635592906279720158867509739520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (817796453139860079433754869760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-33497721612 : Int) * 817796453139860079433754869760000 ≤ (-24914987008620058543703412079019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 694302728592372572702316225888256 rfl
  have hInt80 : (-24914987008620058543703412079019 : Int) * 1099511627776 < ((-33497721612 : Int)+1) * 817796453139860079433754869760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123493724547487506731438643871743 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P07AtanValue.lo))) = N3.frac (-33497721612) 1099511627776 := root129_rdn_cert (-33497721612 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1635592906279720158867509739520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-33497721554 : Int)-1) * 1635592906279720158867509739520000 < (-49829973932269909172207433291217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1585541416546737713538602639556607 rfl
  have hInt84 : (-49829973932269909172207433291217 : Int) * 1099511627776 ≤ (-33497721554 : Int) * 1635592906279720158867509739520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50051489732982445328907099963392 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P07AtanValue.hi))) = N3.frac (-33497721554) 1099511627776 := root129_rup_cert (-33497721554 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082P07.g.lo = N3.frac (-8374430403) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-33497721612 : Int) * 274877906944 = (-8374430403 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P07AtanValue.lo))) = q11EdgeS004G025082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082P07.g.hi = N3.frac (-16748860777) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-33497721554 : Int) * 549755813888 = (-16748860777 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P07AtanValue.hi))) = q11EdgeS004G025082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082P07.l.lo = N3.frac (210324771823) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (210324771823 : Int) * 1099511627776 = (210324771823 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.lo) = q11EdgeS004G025082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082P07.l.hi = N3.frac (420649543773) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (420649543773 : Int) * 2199023255552 = (420649543773 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P07LogValue.hi) = q11EdgeS004G025082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082P07.a.lo = N3.frac (27672839231) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (27672839231 : Int) * 34359738368 = (27672839231 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS004G025082P07AtanValue.lo = q11EdgeS004G025082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082P07.a.hi = N3.frac (442765427697) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (442765427697 : Int) * 549755813888 = (442765427697 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G025082P07AtanValue.hi = q11EdgeS004G025082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082P07_exact : edge (q11EdgeS004G025082X - pinnedEdge 7) q11EdgeS004G025082Y = q11EdgeS004G025082P07 := by
  rw [q11EdgeS004G025082P07U_exact]
  exact q11EdgeS004G025082P07AtU_exact

end Li2Lean.P0.Q11Data
end
