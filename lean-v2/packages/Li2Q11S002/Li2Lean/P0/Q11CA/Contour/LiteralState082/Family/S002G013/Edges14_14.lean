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
def q11EdgeS002G013082E0U : Rat := ((187939444468151198449 : Rat) / 78528165991004005000)
def q11EdgeS002G013082E0LogArgument : Rat := ((35486410003671046125269551821234980005601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082E0AtanArgument : Rat := ((187939444468151198449 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082E0U_exact : q11EdgeS002G013082X = q11EdgeS002G013082E0U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082E0U = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187939444468151198449 : Int) * 78528165991004005000 = (187939444468151198449 : Int) * 78528165991004005000 := rfl
  have hBridge6 : q11EdgeS002G013082X = q11EdgeS002G013082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G013082E0LogArgument_exact : q11EdgeS002G013082E0U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082E0LogArgument := by
  have hBridge1 : q11EdgeS002G013082E0U = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187939444468151198449 : Int) * (187939444468151198449 : Int) * (6166672853910678022690587926040025000000 : Int) = (35321234786997288108042989321234980005601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082E0U * q11EdgeS002G013082E0U) = N3.frac (35321234786997288108042989321234980005601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0U ^ 2) = (q11EdgeS002G013082E0U * q11EdgeS002G013082E0U) := pow_two q11EdgeS002G013082E0U
  have hBridge8 : (q11EdgeS002G013082E0U ^ 2) = N3.frac (35321234786997288108042989321234980005601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt10 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2570410213750000 : Int) * (2570410213750000 : Int) * (246666914156427120907623517041601 : Int) = (6607008666950320689062500000000 : Int) * 15705633198200801 * 15705633198200801 := rfl
  have hBridge14 : (q11EdgeS002G013082Y * q11EdgeS002G013082Y) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G013082Y ^ 2) = (q11EdgeS002G013082Y * q11EdgeS002G013082Y) := pow_two q11EdgeS002G013082Y
  have hBridge16 : (q11EdgeS002G013082Y ^ 2) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := hBridge15.trans hBridge14
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((35321234786997288108042989321234980005601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (35486410003671046125269551821234980005601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082E0U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (35486410003671046125269551821234980005601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082E0LogArgument = N3.frac (35486410003671046125269551821234980005601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35486410003671046125269551821234980005601 : Int) * 6166672853910678022690587926040025000000 = (35486410003671046125269551821234980005601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082E0U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082E0AtanArgument_exact : q11EdgeS002G013082E0U / q11EdgeS002G013082Y = q11EdgeS002G013082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G013082E0U = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187939444468151198449 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (187939444468151198449 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082E0U / q11EdgeS002G013082Y) = N3.frac (187939444468151198449) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082E0AtanArgument = N3.frac (187939444468151198449) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187939444468151198449 : Int) * 12852051068750000000 = (187939444468151198449 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082E0U / q11EdgeS002G013082Y) = q11EdgeS002G013082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082E0LogK : Int := 3
def q11EdgeS002G013082E0LogDown : Rat := ((49431184053 : Rat) / 68719476736)
def q11EdgeS002G013082E0LogUp : Rat := ((790898944849 : Rat) / 1099511627776)
def q11EdgeS002G013082E0LogY : Rat := ((-19288292683 : Rat) / 118150660789)
theorem q11EdgeS002G013082E0LogK_exact : logRed q11EdgeS002G013082E0LogArgument = q11EdgeS002G013082E0LogK := by
  have hBridge1 : q11EdgeS002G013082E0LogArgument = N3.frac (35486410003671046125269551821234980005601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (555648936400488929248416244688635354401 : Int) * 35486410003671046125269551821234980005601 + (-3197508031045795275870035415250778457344 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082E0LogArgument.num = (35486410003671046125269551821234980005601 : Int) ∧ q11EdgeS002G013082E0LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (555648936400488929248416244688635354401) (-3197508031045795275870035415250778457344) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35486410003671046125269551821234980005601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35486410003671046125269551821234980005601 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35486410003671046125269551821234980005601 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6166672853910678022690587926040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6166672853910678022690587926040025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6166672853910678022690587926040025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24666691415642712090762351704160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35486410003671046125269551821234980005601 : Int) * 1 * (24666691415642712090762351704160100000000 : Int) = (35486410003671046125269551821234980005601 : Int) * 6166672853910678022690587926040025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082E0LogArgument / pow2z (2 : Int)) = N3.frac (35486410003671046125269551821234980005601) (24666691415642712090762351704160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24666691415642712090762351704160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24666691415642712090762351704160099999999 rfl
  have hInt41 : (4 : Int) * 24666691415642712090762351704160100000000 < (35486410003671046125269551821234980005601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7792464348442290012759248647064540016802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G013082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G013082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35486410003671046125269551821234980005601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G013082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G013082E0LogDown_exact : rdn (q11EdgeS002G013082E0LogArgument / pow2z q11EdgeS002G013082E0LogK) = q11EdgeS002G013082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G013082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E0LogArgument = N3.frac (35486410003671046125269551821234980005601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49333382831285424181524703408320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35486410003671046125269551821234980005601 : Int) * 1 * (49333382831285424181524703408320200000000 : Int) = (35486410003671046125269551821234980005601 : Int) * 6166672853910678022690587926040025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E0LogArgument / pow2z q11EdgeS002G013082E0LogK) = N3.frac (35486410003671046125269551821234980005601) (49333382831285424181524703408320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49333382831285424181524703408320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790898944848 : Int) * 49333382831285424181524703408320200000000 ≤ (35486410003671046125269551821234980005601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16801272145910588249462744424839507173376 rfl
  have hInt18 : (35486410003671046125269551821234980005601 : Int) * 1099511627776 < ((790898944848 : Int)+1) * 49333382831285424181524703408320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32532110685374835932061958983480692826623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082E0LogArgument / pow2z q11EdgeS002G013082E0LogK)) = N3.frac (790898944848) 1099511627776 := root129_rdn_cert (790898944848 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082E0LogDown = N3.frac (49431184053) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790898944848 : Int) * 68719476736 = (49431184053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082E0LogArgument / pow2z q11EdgeS002G013082E0LogK)) = q11EdgeS002G013082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082E0LogUp_exact : rup (q11EdgeS002G013082E0LogArgument / pow2z q11EdgeS002G013082E0LogK) = q11EdgeS002G013082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G013082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E0LogArgument = N3.frac (35486410003671046125269551821234980005601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49333382831285424181524703408320200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35486410003671046125269551821234980005601 : Int) * 1 * (49333382831285424181524703408320200000000 : Int) = (35486410003671046125269551821234980005601 : Int) * 6166672853910678022690587926040025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E0LogArgument / pow2z q11EdgeS002G013082E0LogK) = N3.frac (35486410003671046125269551821234980005601) (49333382831285424181524703408320200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49333382831285424181524703408320200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790898944849 : Int)-1) * 49333382831285424181524703408320200000000 < (35486410003671046125269551821234980005601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16801272145910588249462744424839507173375 rfl
  have hInt18 : (35486410003671046125269551821234980005601 : Int) * 1099511627776 ≤ (790898944849 : Int) * 49333382831285424181524703408320200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32532110685374835932061958983480692826624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082E0LogArgument / pow2z q11EdgeS002G013082E0LogK)) = N3.frac (790898944849) 1099511627776 := root129_rup_cert (790898944849 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082E0LogUp = N3.frac (790898944849) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790898944849 : Int) * 1099511627776 = (790898944849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082E0LogArgument / pow2z q11EdgeS002G013082E0LogK)) = q11EdgeS002G013082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082E0LogY_exact : logCoordinate q11EdgeS002G013082E0LogDown = q11EdgeS002G013082E0LogY := by
  have hBridge1 : q11EdgeS002G013082E0LogDown = N3.frac (49431184053) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((49431184053 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-19288292683 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082E0LogDown - (1 : Rat)) = N3.frac (-19288292683) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((49431184053 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (118150660789 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082E0LogDown + (1 : Rat)) = N3.frac (118150660789) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19288292683 : Int) * 68719476736 * (118150660789 : Int) = (-19288292683 : Int) * 68719476736 * (118150660789 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082E0LogDown - (1 : Rat)) / (q11EdgeS002G013082E0LogDown + (1 : Rat))) = N3.frac (-19288292683) (118150660789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082E0LogDown = ((q11EdgeS002G013082E0LogDown - (1 : Rat)) / (q11EdgeS002G013082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082E0LogDown = N3.frac (-19288292683) (118150660789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt23 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19288292683 : Int) * 118150660789 = (-19288292683 : Int) * 118150660789 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082E0LogDown = q11EdgeS002G013082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082E0LogH0 : Rat := ((24070078378063386619249156301688892944407477569453468096612946638583816726979295182992645204327821576470263287484 : Rat) / 23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045)
def q11EdgeS002G013082E0LogH1 : Rat := ((578899364238446326840770751003931990119245510119423416622612049050661217362983986322097551 : Rat) / 1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645)
def q11EdgeS002G013082E0LogH2 : Rat := ((24958643951905292173398736564074817672976670553435624802834052499424 : Rat) / 122413536015925091772065884391209139720808885750930525751775416504245)
def q11EdgeS002G013082E0LogH3 : Rat := ((255853675469623814024404690817487581027173435 : Rat) / 1753828523482639778031943345391135719870998969)
def q11EdgeS002G013082E0LogH4 : Rat := ((14263973564116036834012 : Rat) / 125636207803896078922689)
def q11EdgeS002G013082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082E0LogP1 : Rat := ((372038234625071338489 : Rat) / 13959578644877342102521)
def q11EdgeS002G013082E0LogP2 : Rat := ((138412448022939630181641755052430012803121 : Rat) / 194869835942515530892438149487903968874555441)
def q11EdgeS002G013082E0LogP3 : Rat := ((51494722812588905650629114184448113397984033003156250306624169 : Rat) / 2720300800353890928268130764249091993795753016687345016706120366761)
def q11EdgeS002G013082E0LogP4 : Rat := ((19158005767702964739837666584516902181403116668140701253671642077245431979907340641 : Rat) / 37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481)
def q11EdgeS002G013082E0LogP5 : Rat := ((7127510644753145546371549099688381943282452257284560577768517889910095737298184993555754762666337231449 : Rat) / 530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601)
def q11EdgeS002G013082E0LogP6 : Rat := ((2651706477545364253827480306555848981546891495079682867466118737459529091127190166794894196871702703785219160830881014940561 : Rat) / 7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121)
theorem q11EdgeS002G013082E0LogH6_exact : hsum (q11EdgeS002G013082E0LogY ^ 2) 6 0 = q11EdgeS002G013082E0LogH6 := by
  have hBridge1 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt2 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge6 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge8 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082E0LogH5_exact : hsum (q11EdgeS002G013082E0LogY ^ 2) 5 1 = q11EdgeS002G013082E0LogH5 := by
  have hBridge1 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt2 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge6 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge8 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (372038234625071338489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13959578644877342102521 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH6)) = q11EdgeS002G013082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 5 0 q11EdgeS002G013082E0LogH6 q11EdgeS002G013082E0LogH5 q11EdgeS002G013082E0LogH6_exact hBridge32
theorem q11EdgeS002G013082E0LogH4_exact : hsum (q11EdgeS002G013082E0LogY ^ 2) 4 2 = q11EdgeS002G013082E0LogH4 := by
  have hBridge1 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt2 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge6 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge8 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E0LogH4 = N3.frac (14263973564116036834012) (125636207803896078922689) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (372038234625071338489 : Int) * (1 : Int) * (13959578644877342102521 : Int) = (33821657693188303499 : Int) * 13959578644877342102521 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH5) = N3.frac (33821657693188303499) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125636207803896078922689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13959578644877342102521 + (33821657693188303499 : Int) * 9) * (125636207803896078922689 : Int) = (14263973564116036834012 : Int) * 9 * 13959578644877342102521 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH5)) = N3.frac (14263973564116036834012) (125636207803896078922689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125636207803896078922689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125636207803896078922689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14263973564116036834012 : Int) * 125636207803896078922689 = (14263973564116036834012 : Int) * 125636207803896078922689 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH5)) = q11EdgeS002G013082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 4 1 q11EdgeS002G013082E0LogH5 q11EdgeS002G013082E0LogH4 q11EdgeS002G013082E0LogH5_exact hBridge32
theorem q11EdgeS002G013082E0LogH3_exact : hsum (q11EdgeS002G013082E0LogY ^ 2) 3 3 = q11EdgeS002G013082E0LogH3 := by
  have hBridge1 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt2 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge6 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge8 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E0LogH3 = N3.frac (255853675469623814024404690817487581027173435) (1753828523482639778031943345391135719870998969) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E0LogH4 = N3.frac (14263973564116036834012) (125636207803896078922689) := rfl
  have hInt19 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125636207803896078922689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1753828523482639778031943345391135719870998969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (372038234625071338489 : Int) * (14263973564116036834012 : Int) * (1753828523482639778031943345391135719870998969 : Int) = (5306743543532417162698498618753906759887868 : Int) * 13959578644877342102521 * 125636207803896078922689 := rfl
  have hBridge23 : ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH4) = N3.frac (5306743543532417162698498618753906759887868) (1753828523482639778031943345391135719870998969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1753828523482639778031943345391135719870998969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1753828523482639778031943345391135719870998969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1753828523482639778031943345391135719870998969 + (5306743543532417162698498618753906759887868 : Int) * 7) * (1753828523482639778031943345391135719870998969 : Int) = (255853675469623814024404690817487581027173435 : Int) * 7 * 1753828523482639778031943345391135719870998969 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH4)) = N3.frac (255853675469623814024404690817487581027173435) (1753828523482639778031943345391135719870998969) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1753828523482639778031943345391135719870998969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1753828523482639778031943345391135719870998969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255853675469623814024404690817487581027173435 : Int) * 1753828523482639778031943345391135719870998969 = (255853675469623814024404690817487581027173435 : Int) * 1753828523482639778031943345391135719870998969 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH4)) = q11EdgeS002G013082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 3 2 q11EdgeS002G013082E0LogH4 q11EdgeS002G013082E0LogH3 q11EdgeS002G013082E0LogH4_exact hBridge32
theorem q11EdgeS002G013082E0LogH2_exact : hsum (q11EdgeS002G013082E0LogY ^ 2) 2 4 = q11EdgeS002G013082E0LogH2 := by
  have hBridge1 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt2 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge6 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge8 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E0LogH2 = N3.frac (24958643951905292173398736564074817672976670553435624802834052499424) (122413536015925091772065884391209139720808885750930525751775416504245) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E0LogH3 = N3.frac (255853675469623814024404690817487581027173435) (1753828523482639778031943345391135719870998969) := rfl
  have hInt19 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1753828523482639778031943345391135719870998969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24482707203185018354413176878241827944161777150186105150355083300849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (372038234625071338489 : Int) * (255853675469623814024404690817487581027173435 : Int) * (24482707203185018354413176878241827944161777150186105150355083300849 : Int) = (95187349744054763797111937166597945762978680649903930495793839715 : Int) * 13959578644877342102521 * 1753828523482639778031943345391135719870998969 := rfl
  have hBridge23 : ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH3) = N3.frac (95187349744054763797111937166597945762978680649903930495793839715) (24482707203185018354413176878241827944161777150186105150355083300849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24482707203185018354413176878241827944161777150186105150355083300849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122413536015925091772065884391209139720808885750930525751775416504245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24482707203185018354413176878241827944161777150186105150355083300849 + (95187349744054763797111937166597945762978680649903930495793839715 : Int) * 5) * (122413536015925091772065884391209139720808885750930525751775416504245 : Int) = (24958643951905292173398736564074817672976670553435624802834052499424 : Int) * 5 * 24482707203185018354413176878241827944161777150186105150355083300849 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH3)) = N3.frac (24958643951905292173398736564074817672976670553435624802834052499424) (122413536015925091772065884391209139720808885750930525751775416504245) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122413536015925091772065884391209139720808885750930525751775416504245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122413536015925091772065884391209139720808885750930525751775416504245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24958643951905292173398736564074817672976670553435624802834052499424 : Int) * 122413536015925091772065884391209139720808885750930525751775416504245 = (24958643951905292173398736564074817672976670553435624802834052499424 : Int) * 122413536015925091772065884391209139720808885750930525751775416504245 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH3)) = q11EdgeS002G013082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 2 3 q11EdgeS002G013082E0LogH3 q11EdgeS002G013082E0LogH2 q11EdgeS002G013082E0LogH3_exact hBridge32
theorem q11EdgeS002G013082E0LogH1_exact : hsum (q11EdgeS002G013082E0LogY ^ 2) 1 5 = q11EdgeS002G013082E0LogH1 := by
  have hBridge1 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt2 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge6 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge8 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E0LogH1 = N3.frac (578899364238446326840770751003931990119245510119423416622612049050661217362983986322097551) (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E0LogH2 = N3.frac (24958643951905292173398736564074817672976670553435624802834052499424) (122413536015925091772065884391209139720808885750930525751775416504245) := rfl
  have hInt19 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122413536015925091772065884391209139720808885750930525751775416504245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (372038234625071338489 : Int) * (24958643951905292173398736564074817672976670553435624802834052499424 : Int) * (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 : Int) = (9285569834502558817333113249718587155333981230686152232039777479952478893579055581530336 : Int) * 13959578644877342102521 * 122413536015925091772065884391209139720808885750930525751775416504245 := rfl
  have hBridge23 : ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH2) = N3.frac (9285569834502558817333113249718587155333981230686152232039777479952478893579055581530336) (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 + (9285569834502558817333113249718587155333981230686152232039777479952478893579055581530336 : Int) * 3) * (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 : Int) = (578899364238446326840770751003931990119245510119423416622612049050661217362983986322097551 : Int) * 3 * 1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH2)) = N3.frac (578899364238446326840770751003931990119245510119423416622612049050661217362983986322097551) (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (578899364238446326840770751003931990119245510119423416622612049050661217362983986322097551 : Int) * 1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 = (578899364238446326840770751003931990119245510119423416622612049050661217362983986322097551 : Int) * 1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH2)) = q11EdgeS002G013082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 1 4 q11EdgeS002G013082E0LogH2 q11EdgeS002G013082E0LogH1 q11EdgeS002G013082E0LogH2_exact hBridge32
theorem q11EdgeS002G013082E0LogH0_exact : hsum (q11EdgeS002G013082E0LogY ^ 2) 0 6 = q11EdgeS002G013082E0LogH0 := by
  have hBridge1 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt2 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge6 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge8 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082E0LogH0 = N3.frac (24070078378063386619249156301688892944407477569453468096612946638583816726979295182992645204327821576470263287484) (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082E0LogH1 = N3.frac (578899364238446326840770751003931990119245510119423416622612049050661217362983986322097551) (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645) := rfl
  have hInt19 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (372038234625071338489 : Int) * (578899364238446326840770751003931990119245510119423416622612049050661217362983986322097551 : Int) * (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 : Int) = (215372697496847726796583935074502724766499058563021730747674420461154981123490428149115895343191318481598940439 : Int) * 13959578644877342102521 * 1708841383211831304070312913262640208891734586666211793171716814712126215408214792221701645 := rfl
  have hBridge23 : ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH1) = N3.frac (215372697496847726796583935074502724766499058563021730747674420461154981123490428149115895343191318481598940439) (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 + (215372697496847726796583935074502724766499058563021730747674420461154981123490428149115895343191318481598940439 : Int) * 1) * (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 : Int) = (24070078378063386619249156301688892944407477569453468096612946638583816726979295182992645204327821576470263287484 : Int) * 1 * 23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH1)) = N3.frac (24070078378063386619249156301688892944407477569453468096612946638583816726979295182992645204327821576470263287484) (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24070078378063386619249156301688892944407477569453468096612946638583816726979295182992645204327821576470263287484 : Int) * 23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 = (24070078378063386619249156301688892944407477569453468096612946638583816726979295182992645204327821576470263287484 : Int) * 23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082E0LogY ^ 2) * q11EdgeS002G013082E0LogH1)) = q11EdgeS002G013082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 0 5 q11EdgeS002G013082E0LogH1 q11EdgeS002G013082E0LogH0 q11EdgeS002G013082E0LogH1_exact hBridge32
theorem q11EdgeS002G013082E0LogP0_exact : (q11EdgeS002G013082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082E0LogP0 := by
  have hBridge1 : q11EdgeS002G013082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082E0LogP1_exact : (q11EdgeS002G013082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082E0LogP1 := by
  have hBridge1 : q11EdgeS002G013082E0LogP1 = N3.frac (372038234625071338489) (13959578644877342102521) := rfl
  have hBridge2 : q11EdgeS002G013082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt4 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge8 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge10 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (372038234625071338489 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 1 * 13959578644877342102521 := rfl
  have hBridge15 : (q11EdgeS002G013082E0LogP0 * (q11EdgeS002G013082E0LogY ^ 2)) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (372038234625071338489 : Int) * 13959578644877342102521 = (372038234625071338489 : Int) * 13959578644877342102521 := rfl
  have hBridge19 : (q11EdgeS002G013082E0LogP0 * (q11EdgeS002G013082E0LogY ^ 2)) = q11EdgeS002G013082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 0 q11EdgeS002G013082E0LogP0 q11EdgeS002G013082E0LogP1 q11EdgeS002G013082E0LogP0_exact hBridge19
theorem q11EdgeS002G013082E0LogP2_exact : (q11EdgeS002G013082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082E0LogP2 := by
  have hBridge1 : q11EdgeS002G013082E0LogP2 = N3.frac (138412448022939630181641755052430012803121) (194869835942515530892438149487903968874555441) := rfl
  have hBridge2 : q11EdgeS002G013082E0LogP1 = N3.frac (372038234625071338489) (13959578644877342102521) := rfl
  have hBridge3 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt4 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge8 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge10 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge9.trans hBridge8
  have hInt11 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194869835942515530892438149487903968874555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (372038234625071338489 : Int) * (372038234625071338489 : Int) * (194869835942515530892438149487903968874555441 : Int) = (138412448022939630181641755052430012803121 : Int) * 13959578644877342102521 * 13959578644877342102521 := rfl
  have hBridge15 : (q11EdgeS002G013082E0LogP1 * (q11EdgeS002G013082E0LogY ^ 2)) = N3.frac (138412448022939630181641755052430012803121) (194869835942515530892438149487903968874555441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194869835942515530892438149487903968874555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194869835942515530892438149487903968874555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138412448022939630181641755052430012803121 : Int) * 194869835942515530892438149487903968874555441 = (138412448022939630181641755052430012803121 : Int) * 194869835942515530892438149487903968874555441 := rfl
  have hBridge19 : (q11EdgeS002G013082E0LogP1 * (q11EdgeS002G013082E0LogY ^ 2)) = q11EdgeS002G013082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 1 q11EdgeS002G013082E0LogP1 q11EdgeS002G013082E0LogP2 q11EdgeS002G013082E0LogP1_exact hBridge19
theorem q11EdgeS002G013082E0LogP3_exact : (q11EdgeS002G013082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082E0LogP3 := by
  have hBridge1 : q11EdgeS002G013082E0LogP3 = N3.frac (51494722812588905650629114184448113397984033003156250306624169) (2720300800353890928268130764249091993795753016687345016706120366761) := rfl
  have hBridge2 : q11EdgeS002G013082E0LogP2 = N3.frac (138412448022939630181641755052430012803121) (194869835942515530892438149487903968874555441) := rfl
  have hBridge3 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt4 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge8 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge10 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge9.trans hBridge8
  have hInt11 : (194869835942515530892438149487903968874555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2720300800353890928268130764249091993795753016687345016706120366761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138412448022939630181641755052430012803121 : Int) * (372038234625071338489 : Int) * (2720300800353890928268130764249091993795753016687345016706120366761 : Int) = (51494722812588905650629114184448113397984033003156250306624169 : Int) * 194869835942515530892438149487903968874555441 * 13959578644877342102521 := rfl
  have hBridge15 : (q11EdgeS002G013082E0LogP2 * (q11EdgeS002G013082E0LogY ^ 2)) = N3.frac (51494722812588905650629114184448113397984033003156250306624169) (2720300800353890928268130764249091993795753016687345016706120366761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2720300800353890928268130764249091993795753016687345016706120366761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2720300800353890928268130764249091993795753016687345016706120366761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51494722812588905650629114184448113397984033003156250306624169 : Int) * 2720300800353890928268130764249091993795753016687345016706120366761 = (51494722812588905650629114184448113397984033003156250306624169 : Int) * 2720300800353890928268130764249091993795753016687345016706120366761 := rfl
  have hBridge19 : (q11EdgeS002G013082E0LogP2 * (q11EdgeS002G013082E0LogY ^ 2)) = q11EdgeS002G013082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 2 q11EdgeS002G013082E0LogP2 q11EdgeS002G013082E0LogP3 q11EdgeS002G013082E0LogP2_exact hBridge19
theorem q11EdgeS002G013082E0LogP4_exact : (q11EdgeS002G013082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082E0LogP4 := by
  have hBridge1 : q11EdgeS002G013082E0LogP4 = N3.frac (19158005767702964739837666584516902181403116668140701253671642077245431979907340641) (37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481) := rfl
  have hBridge2 : q11EdgeS002G013082E0LogP3 = N3.frac (51494722812588905650629114184448113397984033003156250306624169) (2720300800353890928268130764249091993795753016687345016706120366761) := rfl
  have hBridge3 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt4 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge8 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge10 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge9.trans hBridge8
  have hInt11 : (2720300800353890928268130764249091993795753016687345016706120366761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51494722812588905650629114184448113397984033003156250306624169 : Int) * (372038234625071338489 : Int) * (37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481 : Int) = (19158005767702964739837666584516902181403116668140701253671642077245431979907340641 : Int) * 2720300800353890928268130764249091993795753016687345016706120366761 * 13959578644877342102521 := rfl
  have hBridge15 : (q11EdgeS002G013082E0LogP3 * (q11EdgeS002G013082E0LogY ^ 2)) = N3.frac (19158005767702964739837666584516902181403116668140701253671642077245431979907340641) (37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19158005767702964739837666584516902181403116668140701253671642077245431979907340641 : Int) * 37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481 = (19158005767702964739837666584516902181403116668140701253671642077245431979907340641 : Int) * 37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481 := rfl
  have hBridge19 : (q11EdgeS002G013082E0LogP3 * (q11EdgeS002G013082E0LogY ^ 2)) = q11EdgeS002G013082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 3 q11EdgeS002G013082E0LogP3 q11EdgeS002G013082E0LogP4 q11EdgeS002G013082E0LogP3_exact hBridge19
theorem q11EdgeS002G013082E0LogP5_exact : (q11EdgeS002G013082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082E0LogP5 := by
  have hBridge1 : q11EdgeS002G013082E0LogP5 = N3.frac (7127510644753145546371549099688381943282452257284560577768517889910095737298184993555754762666337231449) (530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601) := rfl
  have hBridge2 : q11EdgeS002G013082E0LogP4 = N3.frac (19158005767702964739837666584516902181403116668140701253671642077245431979907340641) (37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481) := rfl
  have hBridge3 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt4 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge8 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge10 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge9.trans hBridge8
  have hInt11 : (37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19158005767702964739837666584516902181403116668140701253671642077245431979907340641 : Int) * (372038234625071338489 : Int) * (530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601 : Int) = (7127510644753145546371549099688381943282452257284560577768517889910095737298184993555754762666337231449 : Int) * 37974252960262917868229175850280893530927435259249150959371484771380582564626995382704481 * 13959578644877342102521 := rfl
  have hBridge15 : (q11EdgeS002G013082E0LogP4 * (q11EdgeS002G013082E0LogY ^ 2)) = N3.frac (7127510644753145546371549099688381943282452257284560577768517889910095737298184993555754762666337231449) (530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7127510644753145546371549099688381943282452257284560577768517889910095737298184993555754762666337231449 : Int) * 530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601 = (7127510644753145546371549099688381943282452257284560577768517889910095737298184993555754762666337231449 : Int) * 530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601 := rfl
  have hBridge19 : (q11EdgeS002G013082E0LogP4 * (q11EdgeS002G013082E0LogY ^ 2)) = q11EdgeS002G013082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 4 q11EdgeS002G013082E0LogP4 q11EdgeS002G013082E0LogP5 q11EdgeS002G013082E0LogP4_exact hBridge19
theorem q11EdgeS002G013082E0LogP6_exact : (q11EdgeS002G013082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082E0LogP6 := by
  have hBridge1 : q11EdgeS002G013082E0LogP6 = N3.frac (2651706477545364253827480306555848981546891495079682867466118737459529091127190166794894196871702703785219160830881014940561) (7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121) := rfl
  have hBridge2 : q11EdgeS002G013082E0LogP5 = N3.frac (7127510644753145546371549099688381943282452257284560577768517889910095737298184993555754762666337231449) (530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601) := rfl
  have hBridge3 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hInt4 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge8 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge10 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge9.trans hBridge8
  have hInt11 : (530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7127510644753145546371549099688381943282452257284560577768517889910095737298184993555754762666337231449 : Int) * (372038234625071338489 : Int) * (7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121 : Int) = (2651706477545364253827480306555848981546891495079682867466118737459529091127190166794894196871702703785219160830881014940561 : Int) * 530104570679256419832279385924764227103132855797565474797006049291614705463462327885411762421880672399748096601 * 13959578644877342102521 := rfl
  have hBridge15 : (q11EdgeS002G013082E0LogP5 * (q11EdgeS002G013082E0LogY ^ 2)) = N3.frac (2651706477545364253827480306555848981546891495079682867466118737459529091127190166794894196871702703785219160830881014940561) (7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2651706477545364253827480306555848981546891495079682867466118737459529091127190166794894196871702703785219160830881014940561 : Int) * 7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121 = (2651706477545364253827480306555848981546891495079682867466118737459529091127190166794894196871702703785219160830881014940561 : Int) * 7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121 := rfl
  have hBridge19 : (q11EdgeS002G013082E0LogP5 * (q11EdgeS002G013082E0LogY ^ 2)) = q11EdgeS002G013082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0LogY ^ 2) 5 q11EdgeS002G013082E0LogP5 q11EdgeS002G013082E0LogP6 q11EdgeS002G013082E0LogP5_exact hBridge19
def q11EdgeS002G013082E0LogPositive : QI := ⟨((1924134748795 : Rat) / 1099511627776), ((1924134749061 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082E0LogPositive_exact : logPos q11EdgeS002G013082E0LogArgument q11EdgeS002G013082E0LogK = q11EdgeS002G013082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082E0LogArgument q11EdgeS002G013082E0LogK q11EdgeS002G013082E0LogDown q11EdgeS002G013082E0LogUp q11EdgeS002G013082E0LogY q11EdgeS002G013082E0LogH0 q11EdgeS002G013082E0LogP6 q11EdgeS002G013082E0LogPositive
    q11EdgeS002G013082E0LogDown_exact q11EdgeS002G013082E0LogUp_exact q11EdgeS002G013082E0LogY_exact q11EdgeS002G013082E0LogH0_exact q11EdgeS002G013082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E0LogDown = N3.frac (49431184053) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G013082E0LogUp = N3.frac (790898944849) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082E0LogY = N3.frac (-19288292683) (118150660789) := rfl
  have hBridge7 : q11EdgeS002G013082E0LogH0 = N3.frac (24070078378063386619249156301688892944407477569453468096612946638583816726979295182992645204327821576470263287484) (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045) := rfl
  have hBridge8 : q11EdgeS002G013082E0LogP6 = N3.frac (2651706477545364253827480306555848981546891495079682867466118737459529091127190166794894196871702703785219160830881014940561) (7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (49431184053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49431184052 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (118150660789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118150660788 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19288292683 : Int) * 1 < (0 : Int) * 118150660789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19288292682 rfl
  have hBridge16 : q11EdgeS002G013082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082E0LogY) = N3.frac (19288292683) (118150660789) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19288292683) (118150660789))
  have hInt18 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19288292683 : Int) * (24070078378063386619249156301688892944407477569453468096612946638583816726979295182992645204327821576470263287484 : Int) * (2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505 : Int) = (-464270716658836527838263608447789214321985075373375952996873435732065677657207747970614184537451360846760904335061162679572 : Int) * 118150660789 * 23854705680566538892452572366614390219640978510890446365865272218122661745855804754843529308984630257988664347045 := rfl
  have hBridge22 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0) = N3.frac (-464270716658836527838263608447789214321985075373375952996873435732065677657207747970614184537451360846760904335061162679572) (2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-464270716658836527838263608447789214321985075373375952996873435732065677657207747970614184537451360846760904335061162679572 : Int) * (2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505 : Int) = (-928541433317673055676527216895578428643970150746751905993746871464131355314415495941228369074902721693521808670122325359144 : Int) * 1 * 2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0)) = N3.frac (-928541433317673055676527216895578428643970150746751905993746871464131355314415495941228369074902721693521808670122325359144) (2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (874319195769253272522841143881356035797782388340096585923773895155383036244472793389813160074146620247212925309589299168071404095936084904814469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19288292683 : Int) * (2651706477545364253827480306555848981546891495079682867466118737459529091127190166794894196871702703785219160830881014940561 : Int) * (874319195769253272522841143881356035797782388340096585923773895155383036244472793389813160074146620247212925309589299168071404095936084904814469 : Int) = (51146890648301953137670343141267778841623909245940377554507196794149832977014222316539507299279624751171759143405682480921636416215163 : Int) * 118150660789 * 7400036444406019550686316254093311974035178820214296701979437078841600893625559842994075902342151396354920688429136798706689153631121 := rfl
  have hBridge32 : ((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) = N3.frac (51146890648301953137670343141267778841623909245940377554507196794149832977014222316539507299279624751171759143405682480921636416215163) (874319195769253272522841143881356035797782388340096585923773895155383036244472793389813160074146620247212925309589299168071404095936084904814469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (118150660789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19288292683 : Int) * (-19288292683 : Int) * (13959578644877342102521 : Int) = (372038234625071338489 : Int) * 118150660789 * 118150660789 := rfl
  have hBridge37 : (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) = N3.frac (372038234625071338489) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082E0LogY ^ 2) = (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogY) := pow_two q11EdgeS002G013082E0LogY
  have hBridge39 : (q11EdgeS002G013082E0LogY ^ 2) = N3.frac (372038234625071338489) (13959578644877342102521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13959578644877342102521 - (372038234625071338489 : Int) * 1) * (13959578644877342102521 : Int) = (13587540410252270764032 : Int) * 1 * 13959578644877342102521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2)) = N3.frac (13587540410252270764032) (13959578644877342102521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (874319195769253272522841143881356035797782388340096585923773895155383036244472793389813160074146620247212925309589299168071404095936084904814469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13959578644877342102521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (851017620673921070167289731762926016226899927916822698057915415158029891413018448899266745291779048880729031395320021105683706904278766922498048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13587540410252270764032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (51146890648301953137670343141267778841623909245940377554507196794149832977014222316539507299279624751171759143405682480921636416215163 : Int) * 13959578644877342102521 * (851017620673921070167289731762926016226899927916822698057915415158029891413018448899266745291779048880729031395320021105683706904278766922498048 : Int) = (51146890648301953137670343141267778841623909245940377554507196794149832977014222316539507299279624751171759143405682480921636416215163 : Int) * 874319195769253272522841143881356035797782388340096585923773895155383036244472793389813160074146620247212925309589299168071404095936084904814469 * (13587540410252270764032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2))) = N3.frac (51146890648301953137670343141267778841623909245940377554507196794149832977014222316539507299279624751171759143405682480921636416215163) (851017620673921070167289731762926016226899927916822698057915415158029891413018448899266745291779048880729031395320021105683706904278766922498048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (851017620673921070167289731762926016226899927916822698057915415158029891413018448899266745291779048880729031395320021105683706904278766922498048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (425508810336960535083644865881463008113449963958411349028957707579014945706509224449633372645889524440364515697660010552841853452139383461249024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (51146890648301953137670343141267778841623909245940377554507196794149832977014222316539507299279624751171759143405682480921636416215163 : Int) * (425508810336960535083644865881463008113449963958411349028957707579014945706509224449633372645889524440364515697660010552841853452139383461249024 : Int) = (51146890648301953137670343141267778841623909245940377554507196794149832977014222316539507299279624751171759143405682480921636416215163 : Int) * 1 * 851017620673921070167289731762926016226899927916822698057915415158029891413018448899266745291779048880729031395320021105683706904278766922498048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2)))) = N3.frac (51146890648301953137670343141267778841623909245940377554507196794149832977014222316539507299279624751171759143405682480921636416215163) (425508810336960535083644865881463008113449963958411349028957707579014945706509224449633372645889524440364515697660010552841853452139383461249024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G013082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G013082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G013082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G013082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((790898944849 : Int) * 68719476736 - (49431184053 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G013082E0LogUp - q11EdgeS002G013082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790898944848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (49431184053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (790898944848 : Int) = (1 : Int) * 1099511627776 * (49431184053 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082E0LogUp - q11EdgeS002G013082E0LogDown) / q11EdgeS002G013082E0LogDown) = N3.frac (1) (790898944848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (425508810336960535083644865881463008113449963958411349028957707579014945706509224449633372645889524440364515697660010552841853452139383461249024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-928541433317673055676527216895578428643970150746751905993746871464131355314415495941228369074902721693521808670122325359144 : Int) * 425508810336960535083644865881463008113449963958411349028957707579014945706509224449633372645889524440364515697660010552841853452139383461249024 - (51146890648301953137670343141267778841623909245940377554507196794149832977014222316539507299279624751171759143405682480921636416215163 : Int) * 2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505) * (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 : Int) = (-2102765708733444504389764498791289187982172695201337895784646020317167188472473315008547786512797430066666071460789130997519094526873170522812213 : Int) * 2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505 * 425508810336960535083644865881463008113449963958411349028957707579014945706509224449633372645889524440364515697660010552841853452139383461249024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2))))) = N3.frac (-2102765708733444504389764498791289187982172695201337895784646020317167188472473315008547786512797430066666071460789130997519094526873170522812213) (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2102765708733444504389764498791289187982172695201337895784646020317167188472473315008547786512797430066666071460789130997519094526873170522812213 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360) * (608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000 : Int) = (1065210794424837810171519775412194978311640529138627285552116405788208507549491831725517812465028581385036148730545581141038713711950838638640293991831376341211 : Int) * 6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2))))) + ((q11EdgeS002G013082E0LogK : Rat) * L2.lo)) = N3.frac (1065210794424837810171519775412194978311640529138627285552116405788208507549491831725517812465028581385036148730545581141038713711950838638640293991831376341211) (608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (425508810336960535083644865881463008113449963958411349028957707579014945706509224449633372645889524440364515697660010552841853452139383461249024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-928541433317673055676527216895578428643970150746751905993746871464131355314415495941228369074902721693521808670122325359144 : Int) * 425508810336960535083644865881463008113449963958411349028957707579014945706509224449633372645889524440364515697660010552841853452139383461249024 + (51146890648301953137670343141267778841623909245940377554507196794149832977014222316539507299279624751171759143405682480921636416215163 : Int) * 2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505) * (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 : Int) = (-2102765707199037784940705904661178893744139329952620618406434693681951284647978325698121117016612211088277328925636356695348620099224078036357323 : Int) * 2818449239086048526025939629958331767206880457404255470914145566318556226328395714096131136157422619626204238674891969518505 * 425508810336960535083644865881463008113449963958411349028957707579014945706509224449633372645889524440364515697660010552841853452139383461249024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2))))) = N3.frac (-2102765707199037784940705904661178893744139329952620618406434693681951284647978325698121117016612211088277328925636356695348620099224078036357323) (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790898944848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2102765707199037784940705904661178893744139329952620618406434693681951284647978325698121117016612211088277328925636356695348620099224078036357323 : Int) * 790898944848 + (1 : Int) * 6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360) * (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 : Int) = (-2102765707190967686735832129095078616705245078764039660519279494816081061693897260291442694517819244801661693419672893395531793842280739475149003 : Int) * 6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 * 790898944848 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2))))) + ((q11EdgeS002G013082E0LogUp - q11EdgeS002G013082E0LogDown) / q11EdgeS002G013082E0LogDown)) = N3.frac (-2102765707190967686735832129095078616705245078764039660519279494816081061693897260291442694517819244801661693419672893395531793842280739475149003) (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2102765707190967686735832129095078616705245078764039660519279494816081061693897260291442694517819244801661693419672893395531793842280739475149003 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360) * (608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000 : Int) = (1065210794571939862638206049574618474115062659284841205251830281928728091965392934893829958132273597517890408203409852896429234178849483231167787793458179954469 : Int) * 6382632155054408026254672988221945121701749459376170235434365613685224185597638366744500589688342866605467735464900158292627801782090751918735360 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2))))) + ((q11EdgeS002G013082E0LogUp - q11EdgeS002G013082E0LogDown) / q11EdgeS002G013082E0LogDown)) + ((q11EdgeS002G013082E0LogK : Rat) * L2.hi)) = N3.frac (1065210794571939862638206049574618474115062659284841205251830281928728091965392934893829958132273597517890408203409852896429234178849483231167787793458179954469) (608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1924134748795 : Int) * 608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000 ≤ (1065210794424837810171519775412194978311640529138627285552116405788208507549491831725517812465028581385036148730545581141038713711950838638640293991831376341211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84385626591553056991991352278247623240659641583882515874389635373755224669292007952832302461428166050017162212468654983646721882561813181709448235361801076736 rfl
  have hInt115 : (1065210794424837810171519775412194978311640529138627285552116405788208507549491831725517812465028581385036148730545581141038713711950838638640293991831376341211 : Int) * 1099511627776 < ((1924134748795 : Int)+1) * 608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524309609142853226029427504172972423918702146152644949510510039393283519837318706649113630850829874054416635191334231816416201718788089154290551764638198923263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2))))) + ((q11EdgeS002G013082E0LogK : Rat) * L2.lo))) = N3.frac (1924134748795) 1099511627776 := root129_rdn_cert (1924134748795 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1924134749061 : Int)-1) * 608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000 < (1065210794571939862638206049574618474115062659284841205251830281928728091965392934893829958132273597517890408203409852896429234178849483231167787793458179954469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520565313810669373358863276593906354334773623945861265593112593642952052842450823500953308371015044359123989086955714086544209862842650002146725920543755730943 rfl
  have hInt119 : (1065210794571939862638206049574618474115062659284841205251830281928728091965392934893829958132273597517890408203409852896429234178849483231167787793458179954469 : Int) * 1099511627776 ≤ (1924134749061 : Int) * 608695235734406283021418856451220047159361787736527465384899674767038744506610714601945933312258040104433797403802886800062923601349902336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88129921923736909662555579857313692824588163790666199791787081124086691664159891100992624941242995745309808316847172713518713738507252333853274079456244269056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2))))) + ((q11EdgeS002G013082E0LogUp - q11EdgeS002G013082E0LogDown) / q11EdgeS002G013082E0LogDown)) + ((q11EdgeS002G013082E0LogK : Rat) * L2.hi))) = N3.frac (1924134749061) 1099511627776 := root129_rup_cert (1924134749061 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082E0LogPositive.lo = N3.frac (1924134748795) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G013082E0LogPositive.hi = N3.frac (1924134749061) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1924134748795 : Int) * 1099511627776 = (1924134748795 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2))))) + ((q11EdgeS002G013082E0LogK : Rat) * L2.lo))) = q11EdgeS002G013082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1924134749061 : Int) * 1099511627776 = (1924134749061 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082E0LogY * q11EdgeS002G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082E0LogY) * q11EdgeS002G013082E0LogP6) / ((1 : Rat) - (q11EdgeS002G013082E0LogY ^ 2))))) + ((q11EdgeS002G013082E0LogUp - q11EdgeS002G013082E0LogDown) / q11EdgeS002G013082E0LogDown)) + ((q11EdgeS002G013082E0LogK : Rat) * L2.hi))) = q11EdgeS002G013082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082E0LogValue : QI := ⟨((1924134748795 : Rat) / 1099511627776), ((1924134749061 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082E0LogValue_exact : logI q11EdgeS002G013082E0LogArgument = q11EdgeS002G013082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082E0LogArgument q11EdgeS002G013082E0LogK q11EdgeS002G013082E0LogPositive q11EdgeS002G013082E0LogValue q11EdgeS002G013082E0LogK_exact q11EdgeS002G013082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E0LogArgument = N3.frac (35486410003671046125269551821234980005601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (35486410003671046125269551821234980005601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35486410003671046125269551821234980005600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082E0LogPositive.lo = N3.frac (1924134748795) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082E0LogPositive.hi = N3.frac (1924134749061) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082E0LogValue.lo = N3.frac (1924134748795) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082E0LogValue.hi = N3.frac (1924134749061) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1924134748795 : Int) * 1099511627776 = (1924134748795 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082E0LogPositive.lo = q11EdgeS002G013082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1924134749061 : Int) * 1099511627776 = (1924134749061 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082E0LogPositive.hi = q11EdgeS002G013082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082E0AtanMagnitude : Rat := ((187939444468151198449 : Rat) / 12852051068750000000)
def q11EdgeS002G013082E0AtanReduced : Rat := ((12852051068750000000 : Rat) / 187939444468151198449)
def q11EdgeS002G013082E0AtanRatio : Rat := ((12852051068750000000 : Rat) / 187939444468151198449)
def q11EdgeS002G013082E0AtanDown : Rat := ((4699312733 : Rat) / 68719476736)
def q11EdgeS002G013082E0AtanUp : Rat := ((75189003729 : Rat) / 1099511627776)
def q11EdgeS002G013082E0AtanIndex : Nat := 0
theorem q11EdgeS002G013082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082E0AtanArgument = q11EdgeS002G013082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082E0AtanArgument = N3.frac (187939444468151198449) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (187939444468151198449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187939444468151198449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082E0AtanMagnitude = N3.frac (187939444468151198449) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187939444468151198449 : Int) * 12852051068750000000 = (187939444468151198449 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082E0AtanArgument = q11EdgeS002G013082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082E0AtanMagnitude = q11EdgeS002G013082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G013082E0AtanMagnitude = N3.frac (187939444468151198449) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (187939444468151198449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175087393399401198448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (187939444468151198449 : Int) = (12852051068750000000 : Int) * 1 * (187939444468151198449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082E0AtanMagnitude) = N3.frac (12852051068750000000) (187939444468151198449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082E0AtanReduced = N3.frac (12852051068750000000) (187939444468151198449) := rfl
  have hInt14 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 187939444468151198449 = (12852051068750000000 : Int) * 187939444468151198449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082E0AtanMagnitude) = q11EdgeS002G013082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082E0AtanIndex_exact : atIdx q11EdgeS002G013082E0AtanReduced = q11EdgeS002G013082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G013082E0AtanReduced = N3.frac (12852051068750000000) (187939444468151198449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187939444468151198449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187939444468151198448 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12852051068750000000 : Int) * 8 < (1 : Int) * 187939444468151198449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85123035918151198448 rfl
  have hBridge13 : q11EdgeS002G013082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082E0AtanIndex]
theorem q11EdgeS002G013082E0AtanRatio_exact : (q11EdgeS002G013082E0AtanReduced - (q11EdgeS002G013082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082E0AtanReduced * ((q11EdgeS002G013082E0AtanIndex : Rat) / 4)) = q11EdgeS002G013082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G013082E0AtanReduced = N3.frac (12852051068750000000) (187939444468151198449) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 1 - (0 : Int) * 187939444468151198449) * (187939444468151198449 : Int) = (12852051068750000000 : Int) * 187939444468151198449 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082E0AtanReduced - ((q11EdgeS002G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (12852051068750000000) (187939444468151198449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187939444468151198449 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082E0AtanReduced * ((q11EdgeS002G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082E0AtanReduced * ((q11EdgeS002G013082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12852051068750000000 : Int) * 1 * (187939444468151198449 : Int) = (12852051068750000000 : Int) * 187939444468151198449 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082E0AtanReduced - ((q11EdgeS002G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082E0AtanReduced * ((q11EdgeS002G013082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12852051068750000000) (187939444468151198449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082E0AtanRatio = N3.frac (12852051068750000000) (187939444468151198449) := rfl
  have hInt35 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187939444468151198449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12852051068750000000 : Int) * 187939444468151198449 = (12852051068750000000 : Int) * 187939444468151198449 := rfl
  have hBridge38 : ((q11EdgeS002G013082E0AtanReduced - ((q11EdgeS002G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082E0AtanReduced * ((q11EdgeS002G013082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082E0AtanDown_exact : rdn q11EdgeS002G013082E0AtanRatio = q11EdgeS002G013082E0AtanDown := by
  have hBridge1 : q11EdgeS002G013082E0AtanRatio = N3.frac (12852051068750000000) (187939444468151198449) := rfl
  have hInt2 : 0 < (187939444468151198449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75189003728 : Int) * 187939444468151198449 ≤ (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107523548150471182128 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 < ((75189003728 : Int)+1) * 187939444468151198449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80415896317680016320 rfl
  have hBridge5 : (rdn q11EdgeS002G013082E0AtanRatio) = N3.frac (75189003728) 1099511627776 := root129_rdn_cert (75189003728 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75189003728 : Int) * 68719476736 = (4699312733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082E0AtanRatio) = q11EdgeS002G013082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082E0AtanUp_exact : rup q11EdgeS002G013082E0AtanRatio = q11EdgeS002G013082E0AtanUp := by
  have hBridge1 : q11EdgeS002G013082E0AtanRatio = N3.frac (12852051068750000000) (187939444468151198449) := rfl
  have hInt2 : 0 < (187939444468151198449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75189003729 : Int)-1) * 187939444468151198449 < (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107523548150471182127 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 ≤ (75189003729 : Int) * 187939444468151198449 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80415896317680016321 rfl
  have hBridge5 : (rup q11EdgeS002G013082E0AtanRatio) = N3.frac (75189003729) 1099511627776 := root129_rup_cert (75189003729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082E0AtanUp = N3.frac (75189003729) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75189003729 : Int) * 1099511627776 = (75189003729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082E0AtanRatio) = q11EdgeS002G013082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082E0AtanH0 : Rat := ((8125050553031413267887637244185304855943726535568652854250533244871016237990959680004190092952262171976472180173 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G013082E0AtanH1 : Rat := ((572802013935173396830801938117837239950141554140702270599560671754442315517041236641394203 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G013082E0AtanH2 : Rat := ((72738524091135354675996669573587394705432256890447489580464244914493 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G013082E0AtanH3 : Rat := ((2199774432786263410350266729157736237022583919 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G013082E0AtanH4 : Rat := ((51747279450103273987055 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G013082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082E0AtanP1 : Rat := ((22083540162535929289 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G013082E0AtanP2 : Rat := ((487682746110337418199534429838808045521 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G013082E0AtanP3 : Rat := ((10769761510303449125561288959132860806586260494845549164569 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G013082E0AtanP4 : Rat := ((237834460853719826200372999185607441633995021903925420066876422248760008161441 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G013082E0AtanP5 : Rat := ((5252226868298201042496629386356524702678740145951422669818096373306829408359271835599037272345449 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G013082E0AtanP6 : Rat := ((115987762988813629525518335327918005494277625581097537831800698674282006137064485770193076143785971863875333844955761 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G013082E0AtanH6_exact : hsum (-q11EdgeS002G013082E0AtanDown ^ 2) 6 0 = q11EdgeS002G013082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge8 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (-22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082E0AtanH5_exact : hsum (-q11EdgeS002G013082E0AtanDown ^ 2) 5 1 = q11EdgeS002G013082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge8 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (-22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22083540162535929289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH6)) = q11EdgeS002G013082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E0AtanDown ^ 2) 5 0 q11EdgeS002G013082E0AtanH6 q11EdgeS002G013082E0AtanH5 q11EdgeS002G013082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_66fc46d9b8e6a088 : q11EdgeS002G013082E0AtanH4 = N3.frac (51747279450103273987055) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanH4_exact : hsum (-q11EdgeS002G013082E0AtanDown ^ 2) 4 2 = q11EdgeS002G013082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge8 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (-22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E0AtanH4 = N3.frac (51747279450103273987055) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_66fc46d9b8e6a088
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22083540162535929289 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-22083540162535929289 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH5) = N3.frac (-22083540162535929289) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-22083540162535929289 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51747279450103273987055 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH5)) = N3.frac (51747279450103273987055) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51747279450103273987055 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51747279450103273987055 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH5)) = q11EdgeS002G013082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E0AtanDown ^ 2) 4 1 q11EdgeS002G013082E0AtanH5 q11EdgeS002G013082E0AtanH4 q11EdgeS002G013082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0c50dd5bcabce5fb : q11EdgeS002G013082E0AtanH3 = N3.frac (2199774432786263410350266729157736237022583919) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanH3_exact : hsum (-q11EdgeS002G013082E0AtanDown ^ 2) 3 3 = q11EdgeS002G013082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge8 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (-22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E0AtanH3 = N3.frac (2199774432786263410350266729157736237022583919) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0c50dd5bcabce5fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E0AtanH4 = N3.frac (51747279450103273987055) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_66fc46d9b8e6a088
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-22083540162535929289 : Int) * (51747279450103273987055 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-1142763124038325808824197119207364581353895 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH4) = N3.frac (-1142763124038325808824197119207364581353895) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-1142763124038325808824197119207364581353895 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2199774432786263410350266729157736237022583919 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH4)) = N3.frac (2199774432786263410350266729157736237022583919) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2199774432786263410350266729157736237022583919 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2199774432786263410350266729157736237022583919 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH4)) = q11EdgeS002G013082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E0AtanDown ^ 2) 3 2 q11EdgeS002G013082E0AtanH4 q11EdgeS002G013082E0AtanH3 q11EdgeS002G013082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b5d35eb4ef756240 : q11EdgeS002G013082E0AtanH2 = N3.frac (72738524091135354675996669573587394705432256890447489580464244914493) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanH2_exact : hsum (-q11EdgeS002G013082E0AtanDown ^ 2) 2 4 = q11EdgeS002G013082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge8 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (-22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E0AtanH2 = N3.frac (72738524091135354675996669573587394705432256890447489580464244914493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b5d35eb4ef756240
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E0AtanH3 = N3.frac (2199774432786263410350266729157736237022583919) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0c50dd5bcabce5fb
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-22083540162535929289 : Int) * (2199774432786263410350266729157736237022583919 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-48578807034955141132104722239242978312408844426608903754652503591 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH3) = N3.frac (-48578807034955141132104722239242978312408844426608903754652503591) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-48578807034955141132104722239242978312408844426608903754652503591 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72738524091135354675996669573587394705432256890447489580464244914493 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH3)) = N3.frac (72738524091135354675996669573587394705432256890447489580464244914493) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72738524091135354675996669573587394705432256890447489580464244914493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72738524091135354675996669573587394705432256890447489580464244914493 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH3)) = q11EdgeS002G013082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E0AtanDown ^ 2) 2 3 q11EdgeS002G013082E0AtanH3 q11EdgeS002G013082E0AtanH2 q11EdgeS002G013082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_30af026095573f83 : q11EdgeS002G013082E0AtanH1 = N3.frac (572802013935173396830801938117837239950141554140702270599560671754442315517041236641394203) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanH1_exact : hsum (-q11EdgeS002G013082E0AtanDown ^ 2) 1 5 = q11EdgeS002G013082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge8 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (-22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E0AtanH1 = N3.frac (572802013935173396830801938117837239950141554140702270599560671754442315517041236641394203) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_30af026095573f83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E0AtanH2 = N3.frac (72738524091135354675996669573587394705432256890447489580464244914493) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b5d35eb4ef756240
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-22083540162535929289 : Int) * (72738524091135354675996669573587394705432256890447489580464244914493 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-1606324118130174858664558491740830365885300030234343044175221557156903532434812099285477 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH2) = N3.frac (-1606324118130174858664558491740830365885300030234343044175221557156903532434812099285477) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-1606324118130174858664558491740830365885300030234343044175221557156903532434812099285477 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (572802013935173396830801938117837239950141554140702270599560671754442315517041236641394203 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH2)) = N3.frac (572802013935173396830801938117837239950141554140702270599560671754442315517041236641394203) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (572802013935173396830801938117837239950141554140702270599560671754442315517041236641394203 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (572802013935173396830801938117837239950141554140702270599560671754442315517041236641394203 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH2)) = q11EdgeS002G013082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E0AtanDown ^ 2) 1 4 q11EdgeS002G013082E0AtanH2 q11EdgeS002G013082E0AtanH1 q11EdgeS002G013082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_14dc8e6e4c3c2a85 : q11EdgeS002G013082E0AtanH0 = N3.frac (8125050553031413267887637244185304855943726535568652854250533244871016237990959680004190092952262171976472180173) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanH0_exact : hsum (-q11EdgeS002G013082E0AtanDown ^ 2) 0 6 = q11EdgeS002G013082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge8 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (-22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082E0AtanH0 = N3.frac (8125050553031413267887637244185304855943726535568652854250533244871016237990959680004190092952262171976472180173) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_14dc8e6e4c3c2a85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082E0AtanH1 = N3.frac (572802013935173396830801938117837239950141554140702270599560671754442315517041236641394203) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_30af026095573f83
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-22083540162535929289 : Int) * (572802013935173396830801938117837239950141554140702270599560671754442315517041236641394203 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-12649496279918866749413023689747943913013496398675497750229971488088034031158576597526936450961384029182511667 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH1) = N3.frac (-12649496279918866749413023689747943913013496398675497750229971488088034031158576597526936450961384029182511667) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-12649496279918866749413023689747943913013496398675497750229971488088034031158576597526936450961384029182511667 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8125050553031413267887637244185304855943726535568652854250533244871016237990959680004190092952262171976472180173 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH1)) = N3.frac (8125050553031413267887637244185304855943726535568652854250533244871016237990959680004190092952262171976472180173) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8125050553031413267887637244185304855943726535568652854250533244871016237990959680004190092952262171976472180173 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8125050553031413267887637244185304855943726535568652854250533244871016237990959680004190092952262171976472180173 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082E0AtanDown ^ 2)) * q11EdgeS002G013082E0AtanH1)) = q11EdgeS002G013082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082E0AtanDown ^ 2) 0 5 q11EdgeS002G013082E0AtanH1 q11EdgeS002G013082E0AtanH0 q11EdgeS002G013082E0AtanH1_exact hBridge33
theorem q11EdgeS002G013082E0AtanP0_exact : (q11EdgeS002G013082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G013082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea137b2efa3dce17 : q11EdgeS002G013082E0AtanP1 = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanP1_exact : (q11EdgeS002G013082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G013082E0AtanP1 = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ea137b2efa3dce17
  have hBridge2 : q11EdgeS002G013082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge10 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22083540162535929289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E0AtanP0 * (q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22083540162535929289 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (22083540162535929289 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E0AtanP0 * (q11EdgeS002G013082E0AtanDown ^ 2)) = q11EdgeS002G013082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0AtanDown ^ 2) 0 q11EdgeS002G013082E0AtanP0 q11EdgeS002G013082E0AtanP1 q11EdgeS002G013082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_42c4efac958ae489 : q11EdgeS002G013082E0AtanP2 = N3.frac (487682746110337418199534429838808045521) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanP2_exact : (q11EdgeS002G013082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G013082E0AtanP2 = N3.frac (487682746110337418199534429838808045521) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_42c4efac958ae489
  have hBridge2 : q11EdgeS002G013082E0AtanP1 = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ea137b2efa3dce17
  have hBridge3 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge10 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22083540162535929289 : Int) * (22083540162535929289 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (487682746110337418199534429838808045521 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E0AtanP1 * (q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (487682746110337418199534429838808045521) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (487682746110337418199534429838808045521 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (487682746110337418199534429838808045521 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E0AtanP1 * (q11EdgeS002G013082E0AtanDown ^ 2)) = q11EdgeS002G013082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0AtanDown ^ 2) 1 q11EdgeS002G013082E0AtanP1 q11EdgeS002G013082E0AtanP2 q11EdgeS002G013082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_344b4134fd4537eb : q11EdgeS002G013082E0AtanP3 = N3.frac (10769761510303449125561288959132860806586260494845549164569) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanP3_exact : (q11EdgeS002G013082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G013082E0AtanP3 = N3.frac (10769761510303449125561288959132860806586260494845549164569) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_344b4134fd4537eb
  have hBridge2 : q11EdgeS002G013082E0AtanP2 = N3.frac (487682746110337418199534429838808045521) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_42c4efac958ae489
  have hBridge3 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge10 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (487682746110337418199534429838808045521 : Int) * (22083540162535929289 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (10769761510303449125561288959132860806586260494845549164569 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E0AtanP2 * (q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (10769761510303449125561288959132860806586260494845549164569) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10769761510303449125561288959132860806586260494845549164569 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (10769761510303449125561288959132860806586260494845549164569 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E0AtanP2 * (q11EdgeS002G013082E0AtanDown ^ 2)) = q11EdgeS002G013082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0AtanDown ^ 2) 2 q11EdgeS002G013082E0AtanP2 q11EdgeS002G013082E0AtanP3 q11EdgeS002G013082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d07261be2a403b56 : q11EdgeS002G013082E0AtanP4 = N3.frac (237834460853719826200372999185607441633995021903925420066876422248760008161441) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanP4_exact : (q11EdgeS002G013082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G013082E0AtanP4 = N3.frac (237834460853719826200372999185607441633995021903925420066876422248760008161441) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d07261be2a403b56
  have hBridge2 : q11EdgeS002G013082E0AtanP3 = N3.frac (10769761510303449125561288959132860806586260494845549164569) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_344b4134fd4537eb
  have hBridge3 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge10 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10769761510303449125561288959132860806586260494845549164569 : Int) * (22083540162535929289 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (237834460853719826200372999185607441633995021903925420066876422248760008161441 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E0AtanP3 * (q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (237834460853719826200372999185607441633995021903925420066876422248760008161441) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (237834460853719826200372999185607441633995021903925420066876422248760008161441 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (237834460853719826200372999185607441633995021903925420066876422248760008161441 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E0AtanP3 * (q11EdgeS002G013082E0AtanDown ^ 2)) = q11EdgeS002G013082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0AtanDown ^ 2) 3 q11EdgeS002G013082E0AtanP3 q11EdgeS002G013082E0AtanP4 q11EdgeS002G013082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fc349d2f85afd48a : q11EdgeS002G013082E0AtanP5 = N3.frac (5252226868298201042496629386356524702678740145951422669818096373306829408359271835599037272345449) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanP5_exact : (q11EdgeS002G013082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G013082E0AtanP5 = N3.frac (5252226868298201042496629386356524702678740145951422669818096373306829408359271835599037272345449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fc349d2f85afd48a
  have hBridge2 : q11EdgeS002G013082E0AtanP4 = N3.frac (237834460853719826200372999185607441633995021903925420066876422248760008161441) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d07261be2a403b56
  have hBridge3 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge10 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (237834460853719826200372999185607441633995021903925420066876422248760008161441 : Int) * (22083540162535929289 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (5252226868298201042496629386356524702678740145951422669818096373306829408359271835599037272345449 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E0AtanP4 * (q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (5252226868298201042496629386356524702678740145951422669818096373306829408359271835599037272345449) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5252226868298201042496629386356524702678740145951422669818096373306829408359271835599037272345449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (5252226868298201042496629386356524702678740145951422669818096373306829408359271835599037272345449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E0AtanP4 * (q11EdgeS002G013082E0AtanDown ^ 2)) = q11EdgeS002G013082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0AtanDown ^ 2) 4 q11EdgeS002G013082E0AtanP4 q11EdgeS002G013082E0AtanP5 q11EdgeS002G013082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0dda0b923b598be : q11EdgeS002G013082E0AtanP6 = N3.frac (115987762988813629525518335327918005494277625581097537831800698674282006137064485770193076143785971863875333844955761) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanP6_exact : (q11EdgeS002G013082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G013082E0AtanP6 = N3.frac (115987762988813629525518335327918005494277625581097537831800698674282006137064485770193076143785971863875333844955761) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c0dda0b923b598be
  have hBridge2 : q11EdgeS002G013082E0AtanP5 = N3.frac (5252226868298201042496629386356524702678740145951422669818096373306829408359271835599037272345449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_fc349d2f85afd48a
  have hBridge3 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4699312733 : Int) * (4699312733 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22083540162535929289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082E0AtanDown ^ 2) = (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanDown) := pow_two q11EdgeS002G013082E0AtanDown
  have hBridge10 : (q11EdgeS002G013082E0AtanDown ^ 2) = N3.frac (22083540162535929289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5252226868298201042496629386356524702678740145951422669818096373306829408359271835599037272345449 : Int) * (22083540162535929289 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (115987762988813629525518335327918005494277625581097537831800698674282006137064485770193076143785971863875333844955761 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082E0AtanP5 * (q11EdgeS002G013082E0AtanDown ^ 2)) = N3.frac (115987762988813629525518335327918005494277625581097537831800698674282006137064485770193076143785971863875333844955761) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115987762988813629525518335327918005494277625581097537831800698674282006137064485770193076143785971863875333844955761 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (115987762988813629525518335327918005494277625581097537831800698674282006137064485770193076143785971863875333844955761 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082E0AtanP5 * (q11EdgeS002G013082E0AtanDown ^ 2)) = q11EdgeS002G013082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082E0AtanDown ^ 2) 5 q11EdgeS002G013082E0AtanP5 q11EdgeS002G013082E0AtanP6 q11EdgeS002G013082E0AtanP5_exact hBridge19
def q11EdgeS002G013082E0AtanSeries : QI := ⟨((2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787 : Rat) / (45045 * 2 ^ 468)), ((2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G013082E0AtanShifted : QI := ⟨((2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787 : Rat) / (45045 * 2 ^ 468)), ((2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G013082E0AtanPositive : QI := ⟨((983862728089096943528715220519229658969711326051253939406703867133841213823081424257022854345309483128589452605374159475024229194595366611506934931066887492767 : Rat) / (859165191650390625 * 2 ^ 468)), ((983862728089692560900266327415332689211824223910967704893839571455350314413668123909357319350076050080731368117934118421247248014357994568438824327611282991969 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G013082E0AtanValue : QI := ⟨((413009174649 : Rat) / 274877906944), ((826018349299 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b0a7f81640d91b03 : q11EdgeS002G013082E0AtanSeries.lo = N3.frac (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba38a3f9ac94fd1a : q11EdgeS002G013082E0AtanSeries.hi = N3.frac (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanSeries_exact : atser q11EdgeS002G013082E0AtanRatio = q11EdgeS002G013082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082E0AtanRatio q11EdgeS002G013082E0AtanDown q11EdgeS002G013082E0AtanUp q11EdgeS002G013082E0AtanH0 q11EdgeS002G013082E0AtanP6 q11EdgeS002G013082E0AtanSeries
    q11EdgeS002G013082E0AtanDown_exact q11EdgeS002G013082E0AtanUp_exact q11EdgeS002G013082E0AtanH0_exact q11EdgeS002G013082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E0AtanDown = N3.frac (4699312733) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G013082E0AtanUp = N3.frac (75189003729) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082E0AtanH0 = N3.frac (8125050553031413267887637244185304855943726535568652854250533244871016237990959680004190092952262171976472180173) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_14dc8e6e4c3c2a85
  have hBridge7 : q11EdgeS002G013082E0AtanP6 = N3.frac (115987762988813629525518335327918005494277625581097537831800698674282006137064485770193076143785971863875333844955761) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c0dda0b923b598be
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (4699312733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4699312733 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4699312733 : Int) * (8125050553031413267887637244185304855943726535568652854250533244871016237990959680004190092952262171976472180173 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (38182153520129212118769513714885033321023084840067747753636324049662173549840675163133295997163019185923271492707249042809 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanH0) = N3.frac (38182153520129212118769513714885033321023084840067747753636324049662173549840675163133295997163019185923271492707249042809) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4699312733 : Int) * (115987762988813629525518335327918005494277625581097537831800698674282006137064485770193076143785971863875333844955761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (545062771485518025793213061631448813599222804530258183647930235598349651072691281221965634590931956406689099062226455489004813 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanP6) = N3.frac (545062771485518025793213061631448813599222804530258183647930235598349651072691281221965634590931956406689099062226455489004813) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (545062771485518025793213061631448813599222804530258183647930235598349651072691281221965634590931956406689099062226455489004813 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (545062771485518025793213061631448813599222804530258183647930235598349651072691281221965634590931956406689099062226455489004813 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanP6) / (13 : Rat)) = N3.frac (545062771485518025793213061631448813599222804530258183647930235598349651072691281221965634590931956406689099062226455489004813) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((38182153520129212118769513714885033321023084840067747753636324049662173549840675163133295997163019185923271492707249042809 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (545062771485518025793213061631448813599222804530258183647930235598349651072691281221965634590931956406689099062226455489004813 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanH0) - ((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanP6) / (13 : Rat))) = N3.frac (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((38182153520129212118769513714885033321023084840067747753636324049662173549840675163133295997163019185923271492707249042809 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (545062771485518025793213061631448813599222804530258183647930235598349651072691281221965634590931956406689099062226455489004813 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (2344031586354140487432214022815192936318707425371788150526224419590473618273788384513405662539673422885788161337517901414522378570087284744133877 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanH0) + ((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanP6) / (13 : Rat))) = N3.frac (2344031586354140487432214022815192936318707425371788150526224419590473618273788384513405662539673422885788161337517901414522378570087284744133877) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75189003729 : Int) * 68719476736 - (4699312733 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G013082E0AtanUp - q11EdgeS002G013082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2344031586354140487432214022815192936318707425371788150526224419590473618273788384513405662539673422885788161337517901414522378570087284744133877 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanH0) + ((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G013082E0AtanUp - q11EdgeS002G013082E0AtanDown)) = N3.frac (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082E0AtanSeries.lo = N3.frac (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b0a7f81640d91b03
  have hBridge52 : q11EdgeS002G013082E0AtanSeries.hi = N3.frac (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ba38a3f9ac94fd1a
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanH0) - ((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanP6) / (13 : Rat))) = q11EdgeS002G013082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanH0) + ((q11EdgeS002G013082E0AtanDown * q11EdgeS002G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G013082E0AtanUp - q11EdgeS002G013082E0AtanDown)) = q11EdgeS002G013082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e867d1b2b9dd91c8 : q11EdgeS002G013082E0AtanShifted.lo = N3.frac (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8f34ff5ae8935dd : q11EdgeS002G013082E0AtanShifted.hi = N3.frac (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanShifted_exact : atanS q11EdgeS002G013082E0AtanReduced = q11EdgeS002G013082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082E0AtanReduced q11EdgeS002G013082E0AtanRatio q11EdgeS002G013082E0AtanIndex q11EdgeS002G013082E0AtanSeries q11EdgeS002G013082E0AtanShifted
    q11EdgeS002G013082E0AtanIndex_exact q11EdgeS002G013082E0AtanRatio_exact q11EdgeS002G013082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E0AtanSeries.lo = N3.frac (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b0a7f81640d91b03
  have hBridge5 : q11EdgeS002G013082E0AtanSeries.hi = N3.frac (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ba38a3f9ac94fd1a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082E0AtanSeries.lo) = N3.frac (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082E0AtanSeries.hi) = N3.frac (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082E0AtanShifted.lo = N3.frac (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e867d1b2b9dd91c8
  have hBridge17 : q11EdgeS002G013082E0AtanShifted.hi = N3.frac (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8f34ff5ae8935dd
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082E0AtanSeries.lo) = q11EdgeS002G013082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082E0AtanSeries.hi) = q11EdgeS002G013082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4cd2b4a6bdbf0d63 : q11EdgeS002G013082E0AtanPositive.lo = N3.frac (983862728089096943528715220519229658969711326051253939406703867133841213823081424257022854345309483128589452605374159475024229194595366611506934931066887492767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de90d223fd595e39 : q11EdgeS002G013082E0AtanPositive.hi = N3.frac (983862728089692560900266327415332689211824223910967704893839571455350314413668123909357319350076050080731368117934118421247248014357994568438824327611282991969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082E0AtanPositive_exact : atanP q11EdgeS002G013082E0AtanMagnitude = q11EdgeS002G013082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082E0AtanMagnitude q11EdgeS002G013082E0AtanReduced q11EdgeS002G013082E0AtanShifted q11EdgeS002G013082E0AtanPositive
    q11EdgeS002G013082E0AtanReduced_exact q11EdgeS002G013082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E0AtanMagnitude = N3.frac (187939444468151198449) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (187939444468151198449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175087393399401198448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082E0AtanShifted.lo = N3.frac (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e867d1b2b9dd91c8
  have hBridge24 : q11EdgeS002G013082E0AtanShifted.hi = N3.frac (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8f34ff5ae8935dd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (2344031586385364214025132049152620353049888726727111727541300333997612181450984788715931764087132334666528403161367148188961484543346319978929397 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (983862728089096943528715220519229658969711326051253939406703867133841213823081424257022854345309483128589452605374159475024229194595366611506934931066887492767 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082E0AtanShifted.hi) = N3.frac (983862728089096943528715220519229658969711326051253939406703867133841213823081424257022854345309483128589452605374159475024229194595366611506934931066887492767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (2344031586354136710147207628175274189352190319431509907912189024901260938117255687950323728789094554663940446179060003059065877340750745940779787 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (983862728089692560900266327415332689211824223910967704893839571455350314413668123909357319350076050080731368117934118421247248014357994568438824327611282991969 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082E0AtanShifted.lo) = N3.frac (983862728089692560900266327415332689211824223910967704893839571455350314413668123909357319350076050080731368117934118421247248014357994568438824327611282991969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082E0AtanPositive.lo = N3.frac (983862728089096943528715220519229658969711326051253939406703867133841213823081424257022854345309483128589452605374159475024229194595366611506934931066887492767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4cd2b4a6bdbf0d63
  have hBridge46 : q11EdgeS002G013082E0AtanPositive.hi = N3.frac (983862728089692560900266327415332689211824223910967704893839571455350314413668123909357319350076050080731368117934118421247248014357994568438824327611282991969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de90d223fd595e39
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (983862728089096943528715220519229658969711326051253939406703867133841213823081424257022854345309483128589452605374159475024229194595366611506934931066887492767 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (983862728089096943528715220519229658969711326051253939406703867133841213823081424257022854345309483128589452605374159475024229194595366611506934931066887492767 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082E0AtanShifted.hi) = q11EdgeS002G013082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (983862728089692560900266327415332689211824223910967704893839571455350314413668123909357319350076050080731368117934118421247248014357994568438824327611282991969 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (983862728089692560900266327415332689211824223910967704893839571455350314413668123909357319350076050080731368117934118421247248014357994568438824327611282991969 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082E0AtanShifted.lo) = q11EdgeS002G013082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082E0AtanValue_exact : atanI q11EdgeS002G013082E0AtanArgument = q11EdgeS002G013082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082E0AtanArgument q11EdgeS002G013082E0AtanMagnitude q11EdgeS002G013082E0AtanPositive q11EdgeS002G013082E0AtanValue
    q11EdgeS002G013082E0AtanMagnitude_exact q11EdgeS002G013082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E0AtanArgument = N3.frac (187939444468151198449) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (187939444468151198449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187939444468151198449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082E0AtanPositive.lo = N3.frac (983862728089096943528715220519229658969711326051253939406703867133841213823081424257022854345309483128589452605374159475024229194595366611506934931066887492767) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4cd2b4a6bdbf0d63
  have hBridge10 : q11EdgeS002G013082E0AtanPositive.hi = N3.frac (983862728089692560900266327415332689211824223910967704893839571455350314413668123909357319350076050080731368117934118421247248014357994568438824327611282991969) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de90d223fd595e39
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1652036698596 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (983862728089096943528715220519229658969711326051253939406703867133841213823081424257022854345309483128589452605374159475024229194595366611506934931066887492767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 193323195979006061075745305064031806416135774664260222970003853703284776854248901814597647599649941586354542131497498375010198650300559291467819506099596296192 rfl
  have hInt13 : (983862728089096943528715220519229658969711326051253939406703867133841213823081424257022854345309483128589452605374159475024229194595366611506934931066887492767 : Int) * 1099511627776 < ((1652036698596 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 461485810738906186620140513462271478583059727178944617537590666738553157807111287309967869988379654627336413583587701325311123956918384298932180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G013082E0AtanPositive.lo) = N3.frac (1652036698596) 1099511627776 := root129_rdn_cert (1652036698596 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1652036698598 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (983862728089692560900266327415332689211824223910967704893839571455350314413668123909357319350076050080731368117934118421247248014357994568438824327611282991969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 193402414986913950688681179049436232715249057015963228813118172415151919786769608467027758464464960346129420177817368312578298900748548858790464283618725330943 rfl
  have hInt17 : (983862728089692560900266327415332689211824223910967704893839571455350314413668123909357319350076050080731368117934118421247248014357994568438824327611282991969 : Int) * 1099511627776 ≤ (1652036698598 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 461406591730998297007204639476867052283946444827241611694476348026686014874590580657537759123564635867561535537267831387743023706470394731609535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G013082E0AtanPositive.hi) = N3.frac (1652036698598) 1099511627776 := root129_rup_cert (1652036698598 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082E0AtanValue.lo = N3.frac (413009174649) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G013082E0AtanValue.hi = N3.frac (826018349299) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652036698596 : Int) * 274877906944 = (413009174649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082E0AtanPositive.lo) = q11EdgeS002G013082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652036698598 : Int) * 549755813888 = (826018349299 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082E0AtanPositive.hi) = q11EdgeS002G013082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082E0 : EV := ⟨⟨((-58566713605 : Rat) / 1099511627776), ((-58566713285 : Rat) / 1099511627776)⟩, ⟨((1924134748795 : Rat) / 2199023255552), ((1924134749061 : Rat) / 2199023255552)⟩, ⟨((413009174649 : Rat) / 274877906944), ((826018349299 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G013082E0AtU_exact : edge q11EdgeS002G013082E0U q11EdgeS002G013082Y = q11EdgeS002G013082E0 := by
  refine q11Edge082_exact q11EdgeS002G013082E0U q11EdgeS002G013082Y q11EdgeS002G013082E0LogArgument q11EdgeS002G013082E0AtanArgument q11EdgeS002G013082E0LogValue q11EdgeS002G013082E0AtanValue q11EdgeS002G013082E0
    q11EdgeS002G013082E0LogArgument_exact q11EdgeS002G013082E0AtanArgument_exact q11EdgeS002G013082E0LogValue_exact q11EdgeS002G013082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082E0U = N3.frac (187939444468151198449) (78528165991004005000) := rfl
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
  have hInt17 : 0 < (78528165991004005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78528165991004004999 rfl
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (187939444468151198449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187939444468151198449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082E0LogValue.lo = N3.frac (1924134748795) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082E0LogValue.hi = N3.frac (1924134749061) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1924134748795 : Int) * (2199023255552 : Int) = (1924134748795 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.lo) = N3.frac (1924134748795) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1924134749061 : Int) * (2199023255552 : Int) = (1924134749061 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.hi) = N3.frac (1924134749061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082E0AtanValue.lo = N3.frac (413009174649) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G013082E0AtanValue.hi = N3.frac (826018349299) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1924134748795 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-274888506757 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.lo) - (1 : Rat)) = N3.frac (-274888506757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187939444468151198449 : Int) * (-274888506757 : Int) * (172685263230065475420170485760000 : Int) = (-51662393250590206986145584419893 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.lo) - (1 : Rat))) = N3.frac (-51662393250590206986145584419893) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269820723796977305344016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (413009174649 : Int) * (269820723796977305344016384 : Int) = (66350187555640448201484375 : Int) * 15705633198200801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082E0AtanValue.lo) = N3.frac (66350187555640448201484375) (269820723796977305344016384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269820723796977305344016384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-51662393250590206986145584419893 : Int) * 269820723796977305344016384 + (66350187555640448201484375 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (-9198273214980320137195584419893 : Int) * 172685263230065475420170485760000 * 269820723796977305344016384 := rfl
  have hBridge57 : ((q11EdgeS002G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E0AtanValue.lo)) = N3.frac (-9198273214980320137195584419893) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1924134749061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-274888506491 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.hi) - (1 : Rat)) = N3.frac (-274888506491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187939444468151198449 : Int) * (-274888506491 : Int) * (172685263230065475420170485760000 : Int) = (-51662393200598314757617365632459 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.hi) - (1 : Rat))) = N3.frac (-51662393200598314757617365632459) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (826018349299 : Int) * (539641447593954610688032768 : Int) = (132700375111441547041328125 : Int) * 15705633198200801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082E0AtanValue.hi) = N3.frac (132700375111441547041328125) (539641447593954610688032768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539641447593954610688032768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-51662393200598314757617365632459 : Int) * 539641447593954610688032768 + (132700375111441547041328125 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (-9198273164937019704392365632459 : Int) * 172685263230065475420170485760000 * 539641447593954610688032768 := rfl
  have hBridge77 : ((q11EdgeS002G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E0AtanValue.hi)) = N3.frac (-9198273164937019704392365632459) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-58566713605 : Int) * 172685263230065475420170485760000 ≤ (-9198273214980320137195584419893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67889342477783210583473659052032 rfl
  have hInt80 : (-9198273214980320137195584419893 : Int) * 1099511627776 < ((-58566713605 : Int)+1) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104795920752282264836696826707967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E0AtanValue.lo))) = N3.frac (-58566713605) 1099511627776 := root129_rdn_cert (-58566713605 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-58566713285 : Int)-1) * 172685263230065475420170485760000 < (-9198273164937019704392365632459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4481090241768947212910975778815 rfl
  have hInt84 : (-9198273164937019704392365632459 : Int) * 1099511627776 ≤ (-58566713285 : Int) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168204172988296528207259509981184 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E0AtanValue.hi))) = N3.frac (-58566713285) 1099511627776 := root129_rup_cert (-58566713285 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082E0.g.lo = N3.frac (-58566713605) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-58566713605 : Int) * 1099511627776 = (-58566713605 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E0AtanValue.lo))) = q11EdgeS002G013082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082E0.g.hi = N3.frac (-58566713285) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-58566713285 : Int) * 1099511627776 = (-58566713285 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082E0AtanValue.hi))) = q11EdgeS002G013082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082E0.l.lo = N3.frac (1924134748795) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1924134748795 : Int) * 2199023255552 = (1924134748795 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.lo) = q11EdgeS002G013082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082E0.l.hi = N3.frac (1924134749061) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1924134749061 : Int) * 2199023255552 = (1924134749061 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082E0LogValue.hi) = q11EdgeS002G013082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082E0.a.lo = N3.frac (413009174649) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (413009174649 : Int) * 274877906944 = (413009174649 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G013082E0AtanValue.lo = q11EdgeS002G013082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082E0.a.hi = N3.frac (826018349299) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (826018349299 : Int) * 549755813888 = (826018349299 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G013082E0AtanValue.hi = q11EdgeS002G013082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082E0_exact : edge (q11EdgeS002G013082X) q11EdgeS002G013082Y = q11EdgeS002G013082E0 := by
  rw [q11EdgeS002G013082E0U_exact]
  exact q11EdgeS002G013082E0AtU_exact

end Li2Lean.P0.Q11Data
end
