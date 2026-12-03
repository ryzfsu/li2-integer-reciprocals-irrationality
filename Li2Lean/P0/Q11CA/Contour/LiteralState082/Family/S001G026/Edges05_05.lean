/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G026.Coordinates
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
def q11EdgeS001G026082P05U : Rat := ((3821820785122416057053 : Rat) / 2506515035971111922500)
def q11EdgeS001G026082P05LogArgument : Rat := ((14691727863933990769496413184234403351044809 : Rat) / 6282617625549264494771067941021646006250000)
def q11EdgeS001G026082P05AtanArgument : Rat := ((3821820785122416057053 : Rat) / 292256309325000000000)
theorem q11EdgeS001G026082P05U_exact : q11EdgeS001G026082X - pinnedEdge 5 = q11EdgeS001G026082P05U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 32 - (28 : Int) * 5013030071942223845000) * (2506515035971111922500 : Int) = (3821820785122416057053 : Int) * 5013030071942223845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G026082X - pinnedEdge 5) = N3.frac (3821820785122416057053) (2506515035971111922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082P05U = N3.frac (3821820785122416057053) (2506515035971111922500) := rfl
  have hInt9 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821820785122416057053 : Int) * 2506515035971111922500 = (3821820785122416057053 : Int) * 2506515035971111922500 := rfl
  have hBridge12 : (q11EdgeS001G026082X - pinnedEdge 5) = q11EdgeS001G026082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082P05LogArgument_exact : q11EdgeS001G026082P05U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082P05LogArgument := by
  have hBridge1 : q11EdgeS001G026082P05U = N3.frac (3821820785122416057053) (2506515035971111922500) := rfl
  have hInt2 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821820785122416057053 : Int) * (3821820785122416057053 : Int) * (6282617625549264494771067941021646006250000 : Int) = (14606314113593720687540788184234403351044809 : Int) * 2506515035971111922500 * 2506515035971111922500 := rfl
  have hBridge6 : (q11EdgeS001G026082P05U * q11EdgeS001G026082P05U) = N3.frac (14606314113593720687540788184234403351044809) (6282617625549264494771067941021646006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05U ^ 2) = (q11EdgeS001G026082P05U * q11EdgeS001G026082P05U) := pow_two q11EdgeS001G026082P05U
  have hBridge8 : (q11EdgeS001G026082P05U ^ 2) = N3.frac (14606314113593720687540788184234403351044809) (6282617625549264494771067941021646006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt10 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116902523730000000 : Int) * (116902523730000000 : Int) * (1005218820087882319163370870563463361 : Int) = (13666200054443213112900000000000000 : Int) * 1002606014388444769 * 1002606014388444769 := rfl
  have hBridge14 : (q11EdgeS001G026082Y * q11EdgeS001G026082Y) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G026082Y ^ 2) = (q11EdgeS001G026082Y * q11EdgeS001G026082Y) := pow_two q11EdgeS001G026082Y
  have hBridge16 : (q11EdgeS001G026082Y ^ 2) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := hBridge15.trans hBridge14
  have hInt17 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14606314113593720687540788184234403351044809 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 6282617625549264494771067941021646006250000) * (6282617625549264494771067941021646006250000 : Int) = (14691727863933990769496413184234403351044809 : Int) * 6282617625549264494771067941021646006250000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082P05U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (14691727863933990769496413184234403351044809) (6282617625549264494771067941021646006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082P05LogArgument = N3.frac (14691727863933990769496413184234403351044809) (6282617625549264494771067941021646006250000) := rfl
  have hInt23 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14691727863933990769496413184234403351044809 : Int) * 6282617625549264494771067941021646006250000 = (14691727863933990769496413184234403351044809 : Int) * 6282617625549264494771067941021646006250000 := rfl
  have hBridge26 : ((q11EdgeS001G026082P05U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082P05AtanArgument_exact : q11EdgeS001G026082P05U / q11EdgeS001G026082Y = q11EdgeS001G026082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G026082P05U = N3.frac (3821820785122416057053) (2506515035971111922500) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3821820785122416057053 : Int) * 1002606014388444769 * (292256309325000000000 : Int) = (3821820785122416057053 : Int) * 2506515035971111922500 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082P05U / q11EdgeS001G026082Y) = N3.frac (3821820785122416057053) (292256309325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082P05AtanArgument = N3.frac (3821820785122416057053) (292256309325000000000) := rfl
  have hInt10 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3821820785122416057053 : Int) * 292256309325000000000 = (3821820785122416057053 : Int) * 292256309325000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082P05U / q11EdgeS001G026082Y) = q11EdgeS001G026082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082P05LogK : Int := 1
def q11EdgeS001G026082P05LogDown : Rat := ((40174649777 : Rat) / 34359738368)
def q11EdgeS001G026082P05LogUp : Rat := ((1285588792865 : Rat) / 1099511627776)
def q11EdgeS001G026082P05LogY : Rat := ((5814911409 : Rat) / 74534388145)
theorem q11EdgeS001G026082P05LogK_exact : logRed q11EdgeS001G026082P05LogArgument = q11EdgeS001G026082P05LogK := by
  have hBridge1 : q11EdgeS001G026082P05LogArgument = N3.frac (14691727863933990769496413184234403351044809) (6282617625549264494771067941021646006250000) := rfl
  have hInt2 : (6282617625549264494771067941021646006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1910933913879011333268619242127682727568089 : Int) * 14691727863933990769496413184234403351044809 + (-4468666199658813100232223084633630847501094 : Int) * 6282617625549264494771067941021646006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082P05LogArgument.num = (14691727863933990769496413184234403351044809 : Int) ∧ q11EdgeS001G026082P05LogArgument.den = (6282617625549264494771067941021646006250000 : Nat) := N3.canonical hInt2 (1910933913879011333268619242127682727568089) (-4468666199658813100232223084633630847501094) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14691727863933990769496413184234403351044809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14691727863933990769496413184234403351044809 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14691727863933990769496413184234403351044809 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6282617625549264494771067941021646006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6282617625549264494771067941021646006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6282617625549264494771067941021646006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12565235251098528989542135882043292012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14691727863933990769496413184234403351044809 : Int) * 1 * (12565235251098528989542135882043292012500000 : Int) = (14691727863933990769496413184234403351044809 : Int) * 6282617625549264494771067941021646006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082P05LogArgument / pow2z (1 : Int)) = N3.frac (14691727863933990769496413184234403351044809) (12565235251098528989542135882043292012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12565235251098528989542135882043292012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12565235251098528989542135882043292012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14691727863933990769496413184234403351044809 : Int) * 3 ≤ (4 : Int) * 12565235251098528989542135882043292012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6185757412592143649679303975469957996865573 rfl
  have hBridge42 : (q11EdgeS001G026082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12565235251098528989542135882043292012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12565235251098528989542135882043292012499999 rfl
  have hInt45 : (2 : Int) * 12565235251098528989542135882043292012500000 ≤ (14691727863933990769496413184234403351044809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18944713089604914329404967788616626028134427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G026082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G026082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14691727863933990769496413184234403351044809 : Int) - (Nat.log2 6282617625549264494771067941021646006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G026082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G026082P05LogDown_exact : rdn (q11EdgeS001G026082P05LogArgument / pow2z q11EdgeS001G026082P05LogK) = q11EdgeS001G026082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P05LogArgument = N3.frac (14691727863933990769496413184234403351044809) (6282617625549264494771067941021646006250000) := rfl
  have hInt10 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12565235251098528989542135882043292012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14691727863933990769496413184234403351044809 : Int) * 1 * (12565235251098528989542135882043292012500000 : Int) = (14691727863933990769496413184234403351044809 : Int) * 6282617625549264494771067941021646006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P05LogArgument / pow2z q11EdgeS001G026082P05LogK) = N3.frac (14691727863933990769496413184234403351044809) (12565235251098528989542135882043292012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12565235251098528989542135882043292012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1285588792864 : Int) * 12565235251098528989542135882043292012500000 ≤ (14691727863933990769496413184234403351044809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4139820393175919330740536708898895105014784 rfl
  have hInt18 : (14691727863933990769496413184234403351044809 : Int) * 1099511627776 < ((1285588792864 : Int)+1) * 12565235251098528989542135882043292012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8425414857922609658801599173144396907485215 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082P05LogArgument / pow2z q11EdgeS001G026082P05LogK)) = N3.frac (1285588792864) 1099511627776 := root129_rdn_cert (1285588792864 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P05LogDown = N3.frac (40174649777) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285588792864 : Int) * 34359738368 = (40174649777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082P05LogArgument / pow2z q11EdgeS001G026082P05LogK)) = q11EdgeS001G026082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P05LogUp_exact : rup (q11EdgeS001G026082P05LogArgument / pow2z q11EdgeS001G026082P05LogK) = q11EdgeS001G026082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G026082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P05LogArgument = N3.frac (14691727863933990769496413184234403351044809) (6282617625549264494771067941021646006250000) := rfl
  have hInt10 : (6282617625549264494771067941021646006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12565235251098528989542135882043292012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14691727863933990769496413184234403351044809 : Int) * 1 * (12565235251098528989542135882043292012500000 : Int) = (14691727863933990769496413184234403351044809 : Int) * 6282617625549264494771067941021646006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P05LogArgument / pow2z q11EdgeS001G026082P05LogK) = N3.frac (14691727863933990769496413184234403351044809) (12565235251098528989542135882043292012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12565235251098528989542135882043292012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1285588792865 : Int)-1) * 12565235251098528989542135882043292012500000 < (14691727863933990769496413184234403351044809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4139820393175919330740536708898895105014783 rfl
  have hInt18 : (14691727863933990769496413184234403351044809 : Int) * 1099511627776 ≤ (1285588792865 : Int) * 12565235251098528989542135882043292012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8425414857922609658801599173144396907485216 rfl
  have hBridge19 : (rup (q11EdgeS001G026082P05LogArgument / pow2z q11EdgeS001G026082P05LogK)) = N3.frac (1285588792865) 1099511627776 := root129_rup_cert (1285588792865 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P05LogUp = N3.frac (1285588792865) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285588792865 : Int) * 1099511627776 = (1285588792865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082P05LogArgument / pow2z q11EdgeS001G026082P05LogK)) = q11EdgeS001G026082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P05LogY_exact : logCoordinate q11EdgeS001G026082P05LogDown = q11EdgeS001G026082P05LogY := by
  have hBridge1 : q11EdgeS001G026082P05LogDown = N3.frac (40174649777) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((40174649777 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (5814911409 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082P05LogDown - (1 : Rat)) = N3.frac (5814911409) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((40174649777 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (74534388145 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082P05LogDown + (1 : Rat)) = N3.frac (74534388145) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5814911409 : Int) * 34359738368 * (74534388145 : Int) = (5814911409 : Int) * 34359738368 * (74534388145 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082P05LogDown - (1 : Rat)) / (q11EdgeS001G026082P05LogDown + (1 : Rat))) = N3.frac (5814911409) (74534388145) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082P05LogDown = ((q11EdgeS001G026082P05LogDown - (1 : Rat)) / (q11EdgeS001G026082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082P05LogDown = N3.frac (5814911409) (74534388145) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt23 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5814911409 : Int) * 74534388145 = (5814911409 : Int) * 74534388145 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082P05LogDown = q11EdgeS001G026082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082P05LogH0 : Rat := ((58323428574690857295131222707236508889535579635065883337433525611694431582359897141339253487711273097924975876 : Rat) / 58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875)
def q11EdgeS001G026082P05LogH1 : Rat := ((10515652922621457753842576277589548023705338573719391911870424712181027159661828088240363 : Rat) / 31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625)
def q11EdgeS001G026082P05LogH2 : Rat := ((378839970529553111799597505280531879280512928480306309903971370016 : Rat) / 1885961527911139522658908457490162928605394291373193795271483296875)
def q11EdgeS001G026082P05LogH3 : Rat := ((48728461247476237221484001793538318234348561 : Rat) / 339484107270640652859004435847240885588556875)
def q11EdgeS001G026082P05LogH4 : Rat := ((61413443929895347238804 : Rat) / 549982126598802137561475)
def q11EdgeS001G026082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P05LogP1 : Rat := ((33813194694518365281 : Rat) / 5555375016149516541025)
def q11EdgeS001G026082P05LogP2 : Rat := ((1143332135449404925974394740592546208961 : Rat) / 30862191570058241169000403258840080508050625)
def q11EdgeS001G026082P05LogP3 : Rat := ((38659712096450171632083427868200891217302077775047553483041 : Rat) / 171451047991921774787173496135469357145944935579381254115589390625)
def q11EdgeS001G026082P05LogP4 : Rat := ((1307208371951296412189608175678945260937293003158720484638189540034053076699521 : Rat) / 952474868506973965129905773596916254800895143924766156725438016217879096215437562890625)
def q11EdgeS001G026082P05LogP5 : Rat := ((44200891187093565706122982370825289811907035067099150941958843096465675376621631182213835755730401 : Rat) / 5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625)
def q11EdgeS001G026082P05LogP6 : Rat := ((1494573339380415724596466170573191633046198113707364571980981560588681615190043331059515071027497312361299330674607681 : Rat) / 29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625)
theorem q11EdgeS001G026082P05LogH6_exact : hsum (q11EdgeS001G026082P05LogY ^ 2) 6 0 = q11EdgeS001G026082P05LogH6 := by
  have hBridge1 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt2 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge6 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge8 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082P05LogH5_exact : hsum (q11EdgeS001G026082P05LogY ^ 2) 5 1 = q11EdgeS001G026082P05LogH5 := by
  have hBridge1 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt2 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge6 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge8 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33813194694518365281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5555375016149516541025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH6)) = q11EdgeS001G026082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 5 0 q11EdgeS001G026082P05LogH6 q11EdgeS001G026082P05LogH5 q11EdgeS001G026082P05LogH6_exact hBridge32
theorem q11EdgeS001G026082P05LogH4_exact : hsum (q11EdgeS001G026082P05LogY ^ 2) 4 2 = q11EdgeS001G026082P05LogH4 := by
  have hBridge1 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt2 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge6 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge8 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P05LogH4 = N3.frac (61413443929895347238804) (549982126598802137561475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61109125177644681951275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33813194694518365281 : Int) * (1 : Int) * (61109125177644681951275 : Int) = (33813194694518365281 : Int) * 5555375016149516541025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH5) = N3.frac (33813194694518365281) (61109125177644681951275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61109125177644681951275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549982126598802137561475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61109125177644681951275 + (33813194694518365281 : Int) * 9) * (549982126598802137561475 : Int) = (61413443929895347238804 : Int) * 9 * 61109125177644681951275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH5)) = N3.frac (61413443929895347238804) (549982126598802137561475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (549982126598802137561475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549982126598802137561475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61413443929895347238804 : Int) * 549982126598802137561475 = (61413443929895347238804 : Int) * 549982126598802137561475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH5)) = q11EdgeS001G026082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 4 1 q11EdgeS001G026082P05LogH5 q11EdgeS001G026082P05LogH4 q11EdgeS001G026082P05LogH5_exact hBridge32
theorem q11EdgeS001G026082P05LogH3_exact : hsum (q11EdgeS001G026082P05LogY ^ 2) 3 3 = q11EdgeS001G026082P05LogH3 := by
  have hBridge1 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt2 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge6 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge8 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P05LogH3 = N3.frac (48728461247476237221484001793538318234348561) (339484107270640652859004435847240885588556875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P05LogH4 = N3.frac (61413443929895347238804) (549982126598802137561475) := rfl
  have hInt19 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (549982126598802137561475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (339484107270640652859004435847240885588556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33813194694518365281 : Int) * (61413443929895347238804 : Int) * (339484107270640652859004435847240885588556875 : Int) = (230731637384715384483368101075334578840436 : Int) * 5555375016149516541025 * 549982126598802137561475 := rfl
  have hBridge23 : ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH4) = N3.frac (230731637384715384483368101075334578840436) (339484107270640652859004435847240885588556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339484107270640652859004435847240885588556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339484107270640652859004435847240885588556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 339484107270640652859004435847240885588556875 + (230731637384715384483368101075334578840436 : Int) * 7) * (339484107270640652859004435847240885588556875 : Int) = (48728461247476237221484001793538318234348561 : Int) * 7 * 339484107270640652859004435847240885588556875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH4)) = N3.frac (48728461247476237221484001793538318234348561) (339484107270640652859004435847240885588556875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339484107270640652859004435847240885588556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339484107270640652859004435847240885588556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48728461247476237221484001793538318234348561 : Int) * 339484107270640652859004435847240885588556875 = (48728461247476237221484001793538318234348561 : Int) * 339484107270640652859004435847240885588556875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH4)) = q11EdgeS001G026082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 3 2 q11EdgeS001G026082P05LogH4 q11EdgeS001G026082P05LogH3 q11EdgeS001G026082P05LogH4_exact hBridge32
theorem q11EdgeS001G026082P05LogH2_exact : hsum (q11EdgeS001G026082P05LogY ^ 2) 2 4 = q11EdgeS001G026082P05LogH2 := by
  have hBridge1 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt2 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge6 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge8 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P05LogH2 = N3.frac (378839970529553111799597505280531879280512928480306309903971370016) (1885961527911139522658908457490162928605394291373193795271483296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P05LogH3 = N3.frac (48728461247476237221484001793538318234348561) (339484107270640652859004435847240885588556875) := rfl
  have hInt19 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339484107270640652859004435847240885588556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1885961527911139522658908457490162928605394291373193795271483296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33813194694518365281 : Int) * (48728461247476237221484001793538318234348561 : Int) * (1885961527911139522658908457490162928605394291373193795271483296875 : Int) = (1647664947325207267815813782499293559434070205667550849674710641 : Int) * 5555375016149516541025 * 339484107270640652859004435847240885588556875 := rfl
  have hBridge23 : ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH3) = N3.frac (1647664947325207267815813782499293559434070205667550849674710641) (1885961527911139522658908457490162928605394291373193795271483296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1885961527911139522658908457490162928605394291373193795271483296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1885961527911139522658908457490162928605394291373193795271483296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1885961527911139522658908457490162928605394291373193795271483296875 + (1647664947325207267815813782499293559434070205667550849674710641 : Int) * 5) * (1885961527911139522658908457490162928605394291373193795271483296875 : Int) = (378839970529553111799597505280531879280512928480306309903971370016 : Int) * 5 * 1885961527911139522658908457490162928605394291373193795271483296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH3)) = N3.frac (378839970529553111799597505280531879280512928480306309903971370016) (1885961527911139522658908457490162928605394291373193795271483296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1885961527911139522658908457490162928605394291373193795271483296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1885961527911139522658908457490162928605394291373193795271483296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (378839970529553111799597505280531879280512928480306309903971370016 : Int) * 1885961527911139522658908457490162928605394291373193795271483296875 = (378839970529553111799597505280531879280512928480306309903971370016 : Int) * 1885961527911139522658908457490162928605394291373193795271483296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH3)) = q11EdgeS001G026082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 2 3 q11EdgeS001G026082P05LogH3 q11EdgeS001G026082P05LogH2 q11EdgeS001G026082P05LogH3_exact hBridge32
theorem q11EdgeS001G026082P05LogH1_exact : hsum (q11EdgeS001G026082P05LogY ^ 2) 1 5 = q11EdgeS001G026082P05LogH1 := by
  have hBridge1 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt2 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge6 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge8 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P05LogH1 = N3.frac (10515652922621457753842576277589548023705338573719391911870424712181027159661828088240363) (31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P05LogH2 = N3.frac (378839970529553111799597505280531879280512928480306309903971370016) (1885961527911139522658908457490162928605394291373193795271483296875) := rfl
  have hInt19 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1885961527911139522658908457490162928605394291373193795271483296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10477223553576713616428963509566078802809846583172427723979818178396670058369813191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33813194694518365281 : Int) * (378839970529553111799597505280531879280512928480306309903971370016 : Int) * (10477223553576713616428963509566078802809846583172427723979818178396670058369813191796875 : Int) = (12809789681581379137870922674489740298497330182321395963535511261452367097338298814496 : Int) * 5555375016149516541025 * 1885961527911139522658908457490162928605394291373193795271483296875 := rfl
  have hBridge23 : ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH2) = N3.frac (12809789681581379137870922674489740298497330182321395963535511261452367097338298814496) (10477223553576713616428963509566078802809846583172427723979818178396670058369813191796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10477223553576713616428963509566078802809846583172427723979818178396670058369813191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10477223553576713616428963509566078802809846583172427723979818178396670058369813191796875 + (12809789681581379137870922674489740298497330182321395963535511261452367097338298814496 : Int) * 3) * (31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625 : Int) = (10515652922621457753842576277589548023705338573719391911870424712181027159661828088240363 : Int) * 3 * 10477223553576713616428963509566078802809846583172427723979818178396670058369813191796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH2)) = N3.frac (10515652922621457753842576277589548023705338573719391911870424712181027159661828088240363) (31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10515652922621457753842576277589548023705338573719391911870424712181027159661828088240363 : Int) * 31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625 = (10515652922621457753842576277589548023705338573719391911870424712181027159661828088240363 : Int) * 31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH2)) = q11EdgeS001G026082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 1 4 q11EdgeS001G026082P05LogH2 q11EdgeS001G026082P05LogH1 q11EdgeS001G026082P05LogH2_exact hBridge32
theorem q11EdgeS001G026082P05LogH0_exact : hsum (q11EdgeS001G026082P05LogY ^ 2) 0 6 = q11EdgeS001G026082P05LogH0 := by
  have hBridge1 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt2 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge6 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge8 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P05LogH0 = N3.frac (58323428574690857295131222707236508889535579635065883337433525611694431582359897141339253487711273097924975876) (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P05LogH1 = N3.frac (10515652922621457753842576277589548023705338573719391911870424712181027159661828088240363) (31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625) := rfl
  have hInt19 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33813194694518365281 : Int) * (10515652922621457753842576277589548023705338573719391911870424712181027159661828088240363 : Int) * (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 : Int) = (118522606537526805758302700501960470742302726848111027643443250765663941554688759538038647123389443520679001 : Int) * 5555375016149516541025 * 31431670660730140849286890528698236408429539749517283171939454535190010175109439575390625 := rfl
  have hBridge23 : ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH1) = N3.frac (118522606537526805758302700501960470742302726848111027643443250765663941554688759538038647123389443520679001) (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 + (118522606537526805758302700501960470742302726848111027643443250765663941554688759538038647123389443520679001 : Int) * 1) * (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 : Int) = (58323428574690857295131222707236508889535579635065883337433525611694431582359897141339253487711273097924975876 : Int) * 1 * 58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH1)) = N3.frac (58323428574690857295131222707236508889535579635065883337433525611694431582359897141339253487711273097924975876) (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58323428574690857295131222707236508889535579635065883337433525611694431582359897141339253487711273097924975876 : Int) * 58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 = (58323428574690857295131222707236508889535579635065883337433525611694431582359897141339253487711273097924975876 : Int) * 58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P05LogY ^ 2) * q11EdgeS001G026082P05LogH1)) = q11EdgeS001G026082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 0 5 q11EdgeS001G026082P05LogH1 q11EdgeS001G026082P05LogH0 q11EdgeS001G026082P05LogH1_exact hBridge32
theorem q11EdgeS001G026082P05LogP0_exact : (q11EdgeS001G026082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P05LogP0 := by
  have hBridge1 : q11EdgeS001G026082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082P05LogP1_exact : (q11EdgeS001G026082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P05LogP1 := by
  have hBridge1 : q11EdgeS001G026082P05LogP1 = N3.frac (33813194694518365281) (5555375016149516541025) := rfl
  have hBridge2 : q11EdgeS001G026082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt4 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge8 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge10 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33813194694518365281 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 1 * 5555375016149516541025 := rfl
  have hBridge15 : (q11EdgeS001G026082P05LogP0 * (q11EdgeS001G026082P05LogY ^ 2)) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33813194694518365281 : Int) * 5555375016149516541025 = (33813194694518365281 : Int) * 5555375016149516541025 := rfl
  have hBridge19 : (q11EdgeS001G026082P05LogP0 * (q11EdgeS001G026082P05LogY ^ 2)) = q11EdgeS001G026082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 0 q11EdgeS001G026082P05LogP0 q11EdgeS001G026082P05LogP1 q11EdgeS001G026082P05LogP0_exact hBridge19
theorem q11EdgeS001G026082P05LogP2_exact : (q11EdgeS001G026082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P05LogP2 := by
  have hBridge1 : q11EdgeS001G026082P05LogP2 = N3.frac (1143332135449404925974394740592546208961) (30862191570058241169000403258840080508050625) := rfl
  have hBridge2 : q11EdgeS001G026082P05LogP1 = N3.frac (33813194694518365281) (5555375016149516541025) := rfl
  have hBridge3 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt4 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge8 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge10 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge9.trans hBridge8
  have hInt11 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30862191570058241169000403258840080508050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33813194694518365281 : Int) * (33813194694518365281 : Int) * (30862191570058241169000403258840080508050625 : Int) = (1143332135449404925974394740592546208961 : Int) * 5555375016149516541025 * 5555375016149516541025 := rfl
  have hBridge15 : (q11EdgeS001G026082P05LogP1 * (q11EdgeS001G026082P05LogY ^ 2)) = N3.frac (1143332135449404925974394740592546208961) (30862191570058241169000403258840080508050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30862191570058241169000403258840080508050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30862191570058241169000403258840080508050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1143332135449404925974394740592546208961 : Int) * 30862191570058241169000403258840080508050625 = (1143332135449404925974394740592546208961 : Int) * 30862191570058241169000403258840080508050625 := rfl
  have hBridge19 : (q11EdgeS001G026082P05LogP1 * (q11EdgeS001G026082P05LogY ^ 2)) = q11EdgeS001G026082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 1 q11EdgeS001G026082P05LogP1 q11EdgeS001G026082P05LogP2 q11EdgeS001G026082P05LogP1_exact hBridge19
theorem q11EdgeS001G026082P05LogP3_exact : (q11EdgeS001G026082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P05LogP3 := by
  have hBridge1 : q11EdgeS001G026082P05LogP3 = N3.frac (38659712096450171632083427868200891217302077775047553483041) (171451047991921774787173496135469357145944935579381254115589390625) := rfl
  have hBridge2 : q11EdgeS001G026082P05LogP2 = N3.frac (1143332135449404925974394740592546208961) (30862191570058241169000403258840080508050625) := rfl
  have hBridge3 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt4 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge8 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge10 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge9.trans hBridge8
  have hInt11 : (30862191570058241169000403258840080508050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171451047991921774787173496135469357145944935579381254115589390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1143332135449404925974394740592546208961 : Int) * (33813194694518365281 : Int) * (171451047991921774787173496135469357145944935579381254115589390625 : Int) = (38659712096450171632083427868200891217302077775047553483041 : Int) * 30862191570058241169000403258840080508050625 * 5555375016149516541025 := rfl
  have hBridge15 : (q11EdgeS001G026082P05LogP2 * (q11EdgeS001G026082P05LogY ^ 2)) = N3.frac (38659712096450171632083427868200891217302077775047553483041) (171451047991921774787173496135469357145944935579381254115589390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171451047991921774787173496135469357145944935579381254115589390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171451047991921774787173496135469357145944935579381254115589390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38659712096450171632083427868200891217302077775047553483041 : Int) * 171451047991921774787173496135469357145944935579381254115589390625 = (38659712096450171632083427868200891217302077775047553483041 : Int) * 171451047991921774787173496135469357145944935579381254115589390625 := rfl
  have hBridge19 : (q11EdgeS001G026082P05LogP2 * (q11EdgeS001G026082P05LogY ^ 2)) = q11EdgeS001G026082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 2 q11EdgeS001G026082P05LogP2 q11EdgeS001G026082P05LogP3 q11EdgeS001G026082P05LogP2_exact hBridge19
theorem q11EdgeS001G026082P05LogP4_exact : (q11EdgeS001G026082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P05LogP4 := by
  have hBridge1 : q11EdgeS001G026082P05LogP4 = N3.frac (1307208371951296412189608175678945260937293003158720484638189540034053076699521) (952474868506973965129905773596916254800895143924766156725438016217879096215437562890625) := rfl
  have hBridge2 : q11EdgeS001G026082P05LogP3 = N3.frac (38659712096450171632083427868200891217302077775047553483041) (171451047991921774787173496135469357145944935579381254115589390625) := rfl
  have hBridge3 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt4 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge8 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge10 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge9.trans hBridge8
  have hInt11 : (171451047991921774787173496135469357145944935579381254115589390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (952474868506973965129905773596916254800895143924766156725438016217879096215437562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38659712096450171632083427868200891217302077775047553483041 : Int) * (33813194694518365281 : Int) * (952474868506973965129905773596916254800895143924766156725438016217879096215437562890625 : Int) = (1307208371951296412189608175678945260937293003158720484638189540034053076699521 : Int) * 171451047991921774787173496135469357145944935579381254115589390625 * 5555375016149516541025 := rfl
  have hBridge15 : (q11EdgeS001G026082P05LogP3 * (q11EdgeS001G026082P05LogY ^ 2)) = N3.frac (1307208371951296412189608175678945260937293003158720484638189540034053076699521) (952474868506973965129905773596916254800895143924766156725438016217879096215437562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (952474868506973965129905773596916254800895143924766156725438016217879096215437562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (952474868506973965129905773596916254800895143924766156725438016217879096215437562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1307208371951296412189608175678945260937293003158720484638189540034053076699521 : Int) * 952474868506973965129905773596916254800895143924766156725438016217879096215437562890625 = (1307208371951296412189608175678945260937293003158720484638189540034053076699521 : Int) * 952474868506973965129905773596916254800895143924766156725438016217879096215437562890625 := rfl
  have hBridge19 : (q11EdgeS001G026082P05LogP3 * (q11EdgeS001G026082P05LogY ^ 2)) = q11EdgeS001G026082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 3 q11EdgeS001G026082P05LogP3 q11EdgeS001G026082P05LogP4 q11EdgeS001G026082P05LogP3_exact hBridge19
theorem q11EdgeS001G026082P05LogP5_exact : (q11EdgeS001G026082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P05LogP5 := by
  have hBridge1 : q11EdgeS001G026082P05LogP5 = N3.frac (44200891187093565706122982370825289811907035067099150941958843096465675376621631182213835755730401) (5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625) := rfl
  have hBridge2 : q11EdgeS001G026082P05LogP4 = N3.frac (1307208371951296412189608175678945260937293003158720484638189540034053076699521) (952474868506973965129905773596916254800895143924766156725438016217879096215437562890625) := rfl
  have hBridge3 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt4 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge8 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge10 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge9.trans hBridge8
  have hInt11 : (952474868506973965129905773596916254800895143924766156725438016217879096215437562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1307208371951296412189608175678945260937293003158720484638189540034053076699521 : Int) * (33813194694518365281 : Int) * (5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625 : Int) = (44200891187093565706122982370825289811907035067099150941958843096465675376621631182213835755730401 : Int) * 952474868506973965129905773596916254800895143924766156725438016217879096215437562890625 * 5555375016149516541025 := rfl
  have hBridge15 : (q11EdgeS001G026082P05LogP4 * (q11EdgeS001G026082P05LogY ^ 2)) = N3.frac (44200891187093565706122982370825289811907035067099150941958843096465675376621631182213835755730401) (5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44200891187093565706122982370825289811907035067099150941958843096465675376621631182213835755730401 : Int) * 5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625 = (44200891187093565706122982370825289811907035067099150941958843096465675376621631182213835755730401 : Int) * 5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625 := rfl
  have hBridge19 : (q11EdgeS001G026082P05LogP4 * (q11EdgeS001G026082P05LogY ^ 2)) = q11EdgeS001G026082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 4 q11EdgeS001G026082P05LogP4 q11EdgeS001G026082P05LogP5 q11EdgeS001G026082P05LogP4_exact hBridge19
theorem q11EdgeS001G026082P05LogP6_exact : (q11EdgeS001G026082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P05LogP6 := by
  have hBridge1 : q11EdgeS001G026082P05LogP6 = N3.frac (1494573339380415724596466170573191633046198113707364571980981560588681615190043331059515071027497312361299330674607681) (29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625) := rfl
  have hBridge2 : q11EdgeS001G026082P05LogP5 = N3.frac (44200891187093565706122982370825289811907035067099150941958843096465675376621631182213835755730401) (5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625) := rfl
  have hBridge3 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hInt4 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge8 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge10 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge9.trans hBridge8
  have hInt11 : (5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44200891187093565706122982370825289811907035067099150941958843096465675376621631182213835755730401 : Int) * (33813194694518365281 : Int) * (29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625 : Int) = (1494573339380415724596466170573191633046198113707364571980981560588681615190043331059515071027497312361299330674607681 : Int) * 5291355088013939135397538182430413492617570628019797482708189305538978876436837125618292258235262150400390625 * 5555375016149516541025 := rfl
  have hBridge15 : (q11EdgeS001G026082P05LogP5 * (q11EdgeS001G026082P05LogY ^ 2)) = N3.frac (1494573339380415724596466170573191633046198113707364571980981560588681615190043331059515071027497312361299330674607681) (29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1494573339380415724596466170573191633046198113707364571980981560588681615190043331059515071027497312361299330674607681 : Int) * 29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625 = (1494573339380415724596466170573191633046198113707364571980981560588681615190043331059515071027497312361299330674607681 : Int) * 29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625 := rfl
  have hBridge19 : (q11EdgeS001G026082P05LogP5 * (q11EdgeS001G026082P05LogY ^ 2)) = q11EdgeS001G026082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05LogY ^ 2) 5 q11EdgeS001G026082P05LogP5 q11EdgeS001G026082P05LogP6 q11EdgeS001G026082P05LogP5_exact hBridge19
def q11EdgeS001G026082P05LogPositive : QI := ⟨((116754101261 : Rat) / 137438953472), ((467016405045 : Rat) / 549755813888)⟩
theorem q11EdgeS001G026082P05LogPositive_exact : logPos q11EdgeS001G026082P05LogArgument q11EdgeS001G026082P05LogK = q11EdgeS001G026082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082P05LogArgument q11EdgeS001G026082P05LogK q11EdgeS001G026082P05LogDown q11EdgeS001G026082P05LogUp q11EdgeS001G026082P05LogY q11EdgeS001G026082P05LogH0 q11EdgeS001G026082P05LogP6 q11EdgeS001G026082P05LogPositive
    q11EdgeS001G026082P05LogDown_exact q11EdgeS001G026082P05LogUp_exact q11EdgeS001G026082P05LogY_exact q11EdgeS001G026082P05LogH0_exact q11EdgeS001G026082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P05LogDown = N3.frac (40174649777) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G026082P05LogUp = N3.frac (1285588792865) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082P05LogY = N3.frac (5814911409) (74534388145) := rfl
  have hBridge7 : q11EdgeS001G026082P05LogH0 = N3.frac (58323428574690857295131222707236508889535579635065883337433525611694431582359897141339253487711273097924975876) (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875) := rfl
  have hBridge8 : q11EdgeS001G026082P05LogP6 = N3.frac (1494573339380415724596466170573191633046198113707364571980981560588681615190043331059515071027497312361299330674607681) (29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (40174649777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40174649776 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (74534388145 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74534388144 rfl
  have hInt15 : (0 : Int) * 74534388145 ≤ (5814911409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5814911409 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G026082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5814911409 : Int) * (58323428574690857295131222707236508889535579635065883337433525611694431582359897141339253487711273097924975876 : Int) * (4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875 : Int) = (339145570230966474733449427072429442403090362731372661485505204858535654030034489031240110645235323235038716447402169284 : Int) * 74534388145 * 58204905968153330489372920006734548418793276908217772309790082360928767640805208381801214840587883654404296875 := rfl
  have hBridge21 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0) = N3.frac (339145570230966474733449427072429442403090362731372661485505204858535654030034489031240110645235323235038716447402169284) (4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (339145570230966474733449427072429442403090362731372661485505204858535654030034489031240110645235323235038716447402169284 : Int) * (4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875 : Int) = (678291140461932949466898854144858884806180725462745322971010409717071308060068978062480221290470646470077432894804338568 : Int) * 1 * 4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0)) = N3.frac (678291140461932949466898854144858884806180725462745322971010409717071308060068978062480221290470646470077432894804338568) (4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2190972763790554292647452643576171103519105700503963541296459953709270327723500112673085263057758326241736400391625766760039981302476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5814911409 : Int) * (1494573339380415724596466170573191633046198113707364571980981560588681615190043331059515071027497312361299330674607681 : Int) * (2190972763790554292647452643576171103519105700503963541296459953709270327723500112673085263057758326241736400391625766760039981302476806640625 : Int) = (8690811562750408388118993056348592096543678835471233536934611407685749480437130668982338244525239474366556208003839870845932529 : Int) * 74534388145 * 29395461857528263642627003463089488322774313162693281022256923951425164378714041064636491127900146073463636942177594725058837890625 := rfl
  have hBridge31 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) = N3.frac (8690811562750408388118993056348592096543678835471233536934611407685749480437130668982338244525239474366556208003839870845932529) (2190972763790554292647452643576171103519105700503963541296459953709270327723500112673085263057758326241736400391625766760039981302476806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (74534388145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5814911409 : Int) * (5814911409 : Int) * (5555375016149516541025 : Int) = (33813194694518365281 : Int) * 74534388145 * 74534388145 := rfl
  have hBridge36 : (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) = N3.frac (33813194694518365281) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G026082P05LogY ^ 2) = (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogY) := pow_two q11EdgeS001G026082P05LogY
  have hBridge38 : (q11EdgeS001G026082P05LogY ^ 2) = N3.frac (33813194694518365281) (5555375016149516541025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5555375016149516541025 - (33813194694518365281 : Int) * 1) * (5555375016149516541025 : Int) = (5521561821454998175744 : Int) * 1 * 5555375016149516541025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2)) = N3.frac (5521561821454998175744) (5555375016149516541025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2190972763790554292647452643576171103519105700503963541296459953709270327723500112673085263057758326241736400391625766760039981302476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5555375016149516541025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2177637248471232935454579279765883001480361316833476835187961178184868321383709724425930114868679338418787075112576830447478321971200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5521561821454998175744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8690811562750408388118993056348592096543678835471233536934611407685749480437130668982338244525239474366556208003839870845932529 : Int) * 5555375016149516541025 * (2177637248471232935454579279765883001480361316833476835187961178184868321383709724425930114868679338418787075112576830447478321971200000000000 : Int) = (8690811562750408388118993056348592096543678835471233536934611407685749480437130668982338244525239474366556208003839870845932529 : Int) * 2190972763790554292647452643576171103519105700503963541296459953709270327723500112673085263057758326241736400391625766760039981302476806640625 * (5521561821454998175744 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2))) = N3.frac (8690811562750408388118993056348592096543678835471233536934611407685749480437130668982338244525239474366556208003839870845932529) (2177637248471232935454579279765883001480361316833476835187961178184868321383709724425930114868679338418787075112576830447478321971200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2177637248471232935454579279765883001480361316833476835187961178184868321383709724425930114868679338418787075112576830447478321971200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1088818624235616467727289639882941500740180658416738417593980589092434160691854862212965057434339669209393537556288415223739160985600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8690811562750408388118993056348592096543678835471233536934611407685749480437130668982338244525239474366556208003839870845932529 : Int) * (1088818624235616467727289639882941500740180658416738417593980589092434160691854862212965057434339669209393537556288415223739160985600000000000 : Int) = (8690811562750408388118993056348592096543678835471233536934611407685749480437130668982338244525239474366556208003839870845932529 : Int) * 1 * 2177637248471232935454579279765883001480361316833476835187961178184868321383709724425930114868679338418787075112576830447478321971200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2)))) = N3.frac (8690811562750408388118993056348592096543678835471233536934611407685749480437130668982338244525239474366556208003839870845932529) (1088818624235616467727289639882941500740180658416738417593980589092434160691854862212965057434339669209393537556288415223739160985600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G026082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G026082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G026082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G026082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1285588792865 : Int) * 34359738368 - (40174649777 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS001G026082P05LogUp - q11EdgeS001G026082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1285588792864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (40174649777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1285588792864 : Int) = (1 : Int) * 1099511627776 * (40174649777 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G026082P05LogUp - q11EdgeS001G026082P05LogDown) / q11EdgeS001G026082P05LogDown) = N3.frac (1) (1285588792864) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1088818624235616467727289639882941500740180658416738417593980589092434160691854862212965057434339669209393537556288415223739160985600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11977004866591781145000186038712356508141987242584122593533786480016775767610403484342615631777736361303328913119172567461130770841600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((678291140461932949466898854144858884806180725462745322971010409717071308060068978062480221290470646470077432894804338568 : Int) * 1088818624235616467727289639882941500740180658416738417593980589092434160691854862212965057434339669209393537556288415223739160985600000000000 - (8690811562750408388118993056348592096543678835471233536934611407685749480437130668982338244525239474366556208003839870845932529 : Int) * 4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875) * (11977004866591781145000186038712356508141987242584122593533786480016775767610403484342615631777736361303328913119172567461130770841600000000000 : Int) = (1872613232502793655658733632406923059940039767609087820665094306567706809842869406874701477079805658784116995396135332957604539477548965389477 : Int) * 4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875 * 1088818624235616467727289639882941500740180658416738417593980589092434160691854862212965057434339669209393537556288415223739160985600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2))))) = N3.frac (1872613232502793655658733632406923059940039767609087820665094306567706809842869406874701477079805658784116995396135332957604539477548965389477) (11977004866591781145000186038712356508141987242584122593533786480016775767610403484342615631777736361303328913119172567461130770841600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G026082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11977004866591781145000186038712356508141987242584122593533786480016775767610403484342615631777736361303328913119172567461130770841600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1872613232502793655658733632406923059940039767609087820665094306567706809842869406874701477079805658784116995396135332957604539477548965389477 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 11977004866591781145000186038712356508141987242584122593533786480016775767610403484342615631777736361303328913119172567461130770841600000000000) * (116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000 : Int) = (99359769407554986947318685391426167174635344429834248393216384806652323045419538234905026580262722941209629694716787262453950066207728590596449545853 : Int) * 11977004866591781145000186038712356508141987242584122593533786480016775767610403484342615631777736361303328913119172567461130770841600000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2))))) + ((q11EdgeS001G026082P05LogK : Rat) * L2.lo)) = N3.frac (99359769407554986947318685391426167174635344429834248393216384806652323045419538234905026580262722941209629694716787262453950066207728590596449545853) (116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1088818624235616467727289639882941500740180658416738417593980589092434160691854862212965057434339669209393537556288415223739160985600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((678291140461932949466898854144858884806180725462745322971010409717071308060068978062480221290470646470077432894804338568 : Int) * 1088818624235616467727289639882941500740180658416738417593980589092434160691854862212965057434339669209393537556288415223739160985600000000000 + (8690811562750408388118993056348592096543678835471233536934611407685749480437130668982338244525239474366556208003839870845932529 : Int) * 4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875) * (2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000 : Int) = (374522646500596970702622828278292335557455887327042356319894934741103874258767698672654218790904654045099310132914279438836124790941515181023 : Int) * 4338267053373567343569384017433988845827634113593568981525127182160982750036291341866779101160911620281470902037060546875 * 1088818624235616467727289639882941500740180658416738417593980589092434160691854862212965057434339669209393537556288415223739160985600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2))))) = N3.frac (374522646500596970702622828278292335557455887327042356319894934741103874258767698672654218790904654045099310132914279438836124790941515181023) (2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1285588792864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((374522646500596970702622828278292335557455887327042356319894934741103874258767698672654218790904654045099310132914279438836124790941515181023 : Int) * 1285588792864 + (1 : Int) * 2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000) * (2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000 : Int) = (374522646502460242214178204099440745583630294920208203776988767522260919203729904224516820203549231227933549237179808222738604273821515181023 : Int) * 2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000 * 1285588792864 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2))))) + ((q11EdgeS001G026082P05LogUp - q11EdgeS001G026082P05LogDown) / q11EdgeS001G026082P05LogDown)) = N3.frac (374522646502460242214178204099440745583630294920208203776988767522260919203729904224516820203549231227933549237179808222738604273821515181023) (2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G026082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((374522646502460242214178204099440745583630294920208203776988767522260919203729904224516820203549231227933549237179808222738604273821515181023 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000) * (116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000 : Int) = (99359769407647834168257497822645624685603234010211841701106926977415818248244869296700919155512243457224213351177152931569104468597160066017339494787 : Int) * 2395400973318356229000037207742471301628397448516824518706757296003355153522080696868523126355547272260665782623834513492226154168320000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2))))) + ((q11EdgeS001G026082P05LogUp - q11EdgeS001G026082P05LogDown) / q11EdgeS001G026082P05LogDown)) + ((q11EdgeS001G026082P05LogK : Rat) * L2.hi)) = N3.frac (99359769407647834168257497822645624685603234010211841701106926977415818248244869296700919155512243457224213351177152931569104468597160066017339494787) (116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934032810088 : Int) * 116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000 ≤ (99359769407554986947318685391426167174635344429834248393216384806652323045419538234905026580262722941209629694716787262453950066207728590596449545853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65461807414813071811406018402291609641592459614355828656963326967592471119307082108953795060174400872916858543672463943086337806316526887087980412928 rfl
  have hInt114 : (99359769407554986947318685391426167174635344429834248393216384806652323045419538234905026580262722941209629694716787262453950066207728590596449545853 : Int) * 1099511627776 < ((934032810088 : Int)+1) * 116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51501130735497290932736423382008746883231634551504743545515056626321354736263264417829560718905055780435962873506955661026267377683473112912019587071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2))))) + ((q11EdgeS001G026082P05LogK : Rat) * L2.lo))) = N3.frac (934032810088) 1099511627776 := root129_rdn_cert (934032810088 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934032810090 : Int)-1) * 116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000 < (99359769407647834168257497822645624685603234010211841701106926977415818248244869296700919155512243457224213351177152931569104468597160066017339494787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50585468293414276213713345185964898905165572124549623465828110551325675225033026865603311207797296489226672403483870899750038021548569354067836403711 rfl
  have hInt118 : (99359769407647834168257497822645624685603234010211841701106926977415818248244869296700919155512243457224213351177152931569104468597160066017339494787 : Int) * 1099511627776 ≤ (934032810090 : Int) * 116962938150310362744142441784300356524824094165860572202478383593913825855570346526783355779079456653352821417179419604112605184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66377469856896086530429096598335457619658522041310948736650273042588150630537319661180044571282160164126149013695548704362567162451430645932163596288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2))))) + ((q11EdgeS001G026082P05LogUp - q11EdgeS001G026082P05LogDown) / q11EdgeS001G026082P05LogDown)) + ((q11EdgeS001G026082P05LogK : Rat) * L2.hi))) = N3.frac (934032810090) 1099511627776 := root129_rup_cert (934032810090 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G026082P05LogPositive.lo = N3.frac (116754101261) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G026082P05LogPositive.hi = N3.frac (467016405045) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934032810088 : Int) * 137438953472 = (116754101261 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2))))) + ((q11EdgeS001G026082P05LogK : Rat) * L2.lo))) = q11EdgeS001G026082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934032810090 : Int) * 549755813888 = (467016405045 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082P05LogY * q11EdgeS001G026082P05LogP6) / ((1 : Rat) - (q11EdgeS001G026082P05LogY ^ 2))))) + ((q11EdgeS001G026082P05LogUp - q11EdgeS001G026082P05LogDown) / q11EdgeS001G026082P05LogDown)) + ((q11EdgeS001G026082P05LogK : Rat) * L2.hi))) = q11EdgeS001G026082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G026082P05LogValue : QI := ⟨((116754101261 : Rat) / 137438953472), ((467016405045 : Rat) / 549755813888)⟩
theorem q11EdgeS001G026082P05LogValue_exact : logI q11EdgeS001G026082P05LogArgument = q11EdgeS001G026082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082P05LogArgument q11EdgeS001G026082P05LogK q11EdgeS001G026082P05LogPositive q11EdgeS001G026082P05LogValue q11EdgeS001G026082P05LogK_exact q11EdgeS001G026082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P05LogArgument = N3.frac (14691727863933990769496413184234403351044809) (6282617625549264494771067941021646006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6282617625549264494771067941021646006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6282617625549264494771067941021646006249999 rfl
  have hInt7 : (0 : Int) * 6282617625549264494771067941021646006250000 < (14691727863933990769496413184234403351044809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14691727863933990769496413184234403351044808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P05LogPositive.lo = N3.frac (116754101261) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G026082P05LogPositive.hi = N3.frac (467016405045) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G026082P05LogValue.lo = N3.frac (116754101261) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G026082P05LogValue.hi = N3.frac (467016405045) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (116754101261 : Int) * 137438953472 = (116754101261 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G026082P05LogPositive.lo = q11EdgeS001G026082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (467016405045 : Int) * 549755813888 = (467016405045 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G026082P05LogPositive.hi = q11EdgeS001G026082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082P05AtanMagnitude : Rat := ((3821820785122416057053 : Rat) / 292256309325000000000)
def q11EdgeS001G026082P05AtanReduced : Rat := ((292256309325000000000 : Rat) / 3821820785122416057053)
def q11EdgeS001G026082P05AtanRatio : Rat := ((292256309325000000000 : Rat) / 3821820785122416057053)
def q11EdgeS001G026082P05AtanDown : Rat := ((84080135741 : Rat) / 1099511627776)
def q11EdgeS001G026082P05AtanUp : Rat := ((42040067871 : Rat) / 549755813888)
def q11EdgeS001G026082P05AtanIndex : Nat := 0
theorem q11EdgeS001G026082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082P05AtanArgument = q11EdgeS001G026082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082P05AtanArgument = N3.frac (3821820785122416057053) (292256309325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (292256309325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292256309324999999999 rfl
  have hInt5 : (0 : Int) * 292256309325000000000 ≤ (3821820785122416057053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3821820785122416057053 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082P05AtanMagnitude = N3.frac (3821820785122416057053) (292256309325000000000) := rfl
  have hInt8 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3821820785122416057053 : Int) * 292256309325000000000 = (3821820785122416057053 : Int) * 292256309325000000000 := rfl
  have hBridge11 : q11EdgeS001G026082P05AtanArgument = q11EdgeS001G026082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082P05AtanMagnitude = q11EdgeS001G026082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G026082P05AtanMagnitude = N3.frac (3821820785122416057053) (292256309325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (292256309325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292256309324999999999 rfl
  have hInt5 : (1 : Int) * 292256309325000000000 < (3821820785122416057053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3529564475797416057052 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (292256309325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 292256309325000000000 * (3821820785122416057053 : Int) = (292256309325000000000 : Int) * 1 * (3821820785122416057053 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082P05AtanMagnitude) = N3.frac (292256309325000000000) (3821820785122416057053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082P05AtanReduced = N3.frac (292256309325000000000) (3821820785122416057053) := rfl
  have hInt14 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (292256309325000000000 : Int) * 3821820785122416057053 = (292256309325000000000 : Int) * 3821820785122416057053 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082P05AtanMagnitude) = q11EdgeS001G026082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082P05AtanIndex_exact : atIdx q11EdgeS001G026082P05AtanReduced = q11EdgeS001G026082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G026082P05AtanReduced = N3.frac (292256309325000000000) (3821820785122416057053) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3821820785122416057053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821820785122416057052 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (292256309325000000000 : Int) * 8 < (1 : Int) * 3821820785122416057053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1483770310522416057052 rfl
  have hBridge13 : q11EdgeS001G026082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082P05AtanIndex]
theorem q11EdgeS001G026082P05AtanRatio_exact : (q11EdgeS001G026082P05AtanReduced - (q11EdgeS001G026082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082P05AtanReduced * ((q11EdgeS001G026082P05AtanIndex : Rat) / 4)) = q11EdgeS001G026082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G026082P05AtanReduced = N3.frac (292256309325000000000) (3821820785122416057053) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((292256309325000000000 : Int) * 1 - (0 : Int) * 3821820785122416057053) * (3821820785122416057053 : Int) = (292256309325000000000 : Int) * 3821820785122416057053 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082P05AtanReduced - ((q11EdgeS001G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (292256309325000000000) (3821820785122416057053) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292256309325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3821820785122416057053 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082P05AtanReduced * ((q11EdgeS001G026082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082P05AtanReduced * ((q11EdgeS001G026082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (292256309325000000000 : Int) * 1 * (3821820785122416057053 : Int) = (292256309325000000000 : Int) * 3821820785122416057053 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P05AtanReduced - ((q11EdgeS001G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P05AtanReduced * ((q11EdgeS001G026082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (292256309325000000000) (3821820785122416057053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082P05AtanRatio = N3.frac (292256309325000000000) (3821820785122416057053) := rfl
  have hInt35 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3821820785122416057053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (292256309325000000000 : Int) * 3821820785122416057053 = (292256309325000000000 : Int) * 3821820785122416057053 := rfl
  have hBridge38 : ((q11EdgeS001G026082P05AtanReduced - ((q11EdgeS001G026082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P05AtanReduced * ((q11EdgeS001G026082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082P05AtanDown_exact : rdn q11EdgeS001G026082P05AtanRatio = q11EdgeS001G026082P05AtanDown := by
  have hBridge1 : q11EdgeS001G026082P05AtanRatio = N3.frac (292256309325000000000) (3821820785122416057053) := rfl
  have hInt2 : 0 < (3821820785122416057053 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84080135741 : Int) * 3821820785122416057053 ≤ (292256309325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2868982432305759568727 rfl
  have hInt4 : (292256309325000000000 : Int) * 1099511627776 < ((84080135741 : Int)+1) * 3821820785122416057053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 952838352816656488325 rfl
  have hBridge5 : (rdn q11EdgeS001G026082P05AtanRatio) = N3.frac (84080135741) 1099511627776 := root129_rdn_cert (84080135741 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84080135741 : Int) * 1099511627776 = (84080135741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082P05AtanRatio) = q11EdgeS001G026082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082P05AtanUp_exact : rup q11EdgeS001G026082P05AtanRatio = q11EdgeS001G026082P05AtanUp := by
  have hBridge1 : q11EdgeS001G026082P05AtanRatio = N3.frac (292256309325000000000) (3821820785122416057053) := rfl
  have hInt2 : 0 < (3821820785122416057053 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84080135742 : Int)-1) * 3821820785122416057053 < (292256309325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2868982432305759568726 rfl
  have hInt4 : (292256309325000000000 : Int) * 1099511627776 ≤ (84080135742 : Int) * 3821820785122416057053 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 952838352816656488326 rfl
  have hBridge5 : (rup q11EdgeS001G026082P05AtanRatio) = N3.frac (84080135742) 1099511627776 := root129_rup_cert (84080135742 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P05AtanUp = N3.frac (42040067871) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84080135742 : Int) * 549755813888 = (42040067871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082P05AtanRatio) = q11EdgeS001G026082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082P05AtanH0 : Rat := ((1275730846630670773413561978776319423570900716602369934884824194078005036836698672716285958702655957811923763948714175887819 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G026082P05AtanH1 : Rat := ((351206426238987644032981772204688024580388857984544005975537177690465848047175255470064588306764621 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G026082P05AtanH2 : Rat := ((174190543668310353415991876007854552574311532475743083931103982126120529499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G026082P05AtanH3 : Rat := ((144033732953004551247116219178912040215619863574255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G026082P05AtanH4 : Rat := ((13234558792724896051196207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G026082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P05AtanP1 : Rat := ((7069469226224985619081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G026082P05AtanP2 : Rat := ((49977395140542096896821994331405260831284561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G026082P05AtanP3 : Rat := ((353313656952948494155343810798089322157377667327246623649062308441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G026082P05AtanP4 : Rat := ((2497740025033880801233575110932505700047591206867148942194594061521020835415741356962721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G026082P05AtanP5 : Rat := ((17657696242087445517508622194762381414372095818507277916042953064766292575779187512174547317932778794023279401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G026082P05AtanP6 : Rat := ((124830540189465769807549139973027769580621836840262836853113379724772733583647109712344317212988392373869000823085169724759819850481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G026082P05AtanH6_exact : hsum (-q11EdgeS001G026082P05AtanDown ^ 2) 6 0 = q11EdgeS001G026082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge8 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (-7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082P05AtanH5_exact : hsum (-q11EdgeS001G026082P05AtanDown ^ 2) 5 1 = q11EdgeS001G026082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge8 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (-7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7069469226224985619081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH6)) = q11EdgeS001G026082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P05AtanDown ^ 2) 5 0 q11EdgeS001G026082P05AtanH6 q11EdgeS001G026082P05AtanH5 q11EdgeS001G026082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea78908fc0cb0c73 : q11EdgeS001G026082P05AtanH4 = N3.frac (13234558792724896051196207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanH4_exact : hsum (-q11EdgeS001G026082P05AtanDown ^ 2) 4 2 = q11EdgeS001G026082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge8 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (-7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P05AtanH4 = N3.frac (13234558792724896051196207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea78908fc0cb0c73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7069469226224985619081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7069469226224985619081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH5) = N3.frac (-7069469226224985619081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7069469226224985619081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13234558792724896051196207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH5)) = N3.frac (13234558792724896051196207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13234558792724896051196207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13234558792724896051196207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH5)) = q11EdgeS001G026082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P05AtanDown ^ 2) 4 1 q11EdgeS001G026082P05AtanH5 q11EdgeS001G026082P05AtanH4 q11EdgeS001G026082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4e1be7e88766e62 : q11EdgeS001G026082P05AtanH3 = N3.frac (144033732953004551247116219178912040215619863574255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanH3_exact : hsum (-q11EdgeS001G026082P05AtanDown ^ 2) 3 3 = q11EdgeS001G026082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge8 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (-7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P05AtanH3 = N3.frac (144033732953004551247116219178912040215619863574255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4e1be7e88766e62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P05AtanH4 = N3.frac (13234558792724896051196207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea78908fc0cb0c73
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7069469226224985619081 : Int) * (13234558792724896051196207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-93561306107833950721225608571425532902494025767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH4) = N3.frac (-93561306107833950721225608571425532902494025767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-93561306107833950721225608571425532902494025767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144033732953004551247116219178912040215619863574255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH4)) = N3.frac (144033732953004551247116219178912040215619863574255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144033732953004551247116219178912040215619863574255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144033732953004551247116219178912040215619863574255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH4)) = q11EdgeS001G026082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P05AtanDown ^ 2) 3 2 q11EdgeS001G026082P05AtanH4 q11EdgeS001G026082P05AtanH3 q11EdgeS001G026082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_836dbb179982a620 : q11EdgeS001G026082P05AtanH2 = N3.frac (174190543668310353415991876007854552574311532475743083931103982126120529499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanH2_exact : hsum (-q11EdgeS001G026082P05AtanDown ^ 2) 2 4 = q11EdgeS001G026082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge8 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (-7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P05AtanH2 = N3.frac (174190543668310353415991876007854552574311532475743083931103982126120529499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_836dbb179982a620
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P05AtanH3 = N3.frac (144033732953004551247116219178912040215619863574255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c4e1be7e88766e62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7069469226224985619081 : Int) * (144033732953004551247116219178912040215619863574255 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-145463148949939042550915313138876098521874662988638584587006360369765665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH3) = N3.frac (-145463148949939042550915313138876098521874662988638584587006360369765665) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-145463148949939042550915313138876098521874662988638584587006360369765665 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174190543668310353415991876007854552574311532475743083931103982126120529499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH3)) = N3.frac (174190543668310353415991876007854552574311532475743083931103982126120529499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174190543668310353415991876007854552574311532475743083931103982126120529499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174190543668310353415991876007854552574311532475743083931103982126120529499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH3)) = q11EdgeS001G026082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P05AtanDown ^ 2) 2 3 q11EdgeS001G026082P05AtanH3 q11EdgeS001G026082P05AtanH2 q11EdgeS001G026082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_991a70687fb2bee7 : q11EdgeS001G026082P05AtanH1 = N3.frac (351206426238987644032981772204688024580388857984544005975537177690465848047175255470064588306764621) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanH1_exact : hsum (-q11EdgeS001G026082P05AtanDown ^ 2) 1 5 = q11EdgeS001G026082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge8 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (-7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P05AtanH1 = N3.frac (351206426238987644032981772204688024580388857984544005975537177690465848047175255470064588306764621) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_991a70687fb2bee7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P05AtanH2 = N3.frac (174190543668310353415991876007854552574311532475743083931103982126120529499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_836dbb179982a620
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7069469226224985619081 : Int) * (174190543668310353415991876007854552574311532475743083931103982126120529499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1231434687962519562196809313288074329057388204303701065724687600200406706630435283724156037770419 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH2) = N3.frac (-1231434687962519562196809313288074329057388204303701065724687600200406706630435283724156037770419) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1231434687962519562196809313288074329057388204303701065724687600200406706630435283724156037770419 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351206426238987644032981772204688024580388857984544005975537177690465848047175255470064588306764621 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH2)) = N3.frac (351206426238987644032981772204688024580388857984544005975537177690465848047175255470064588306764621) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351206426238987644032981772204688024580388857984544005975537177690465848047175255470064588306764621 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351206426238987644032981772204688024580388857984544005975537177690465848047175255470064588306764621 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH2)) = q11EdgeS001G026082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P05AtanDown ^ 2) 1 4 q11EdgeS001G026082P05AtanH2 q11EdgeS001G026082P05AtanH1 q11EdgeS001G026082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_41a67d3b595e8b0f : q11EdgeS001G026082P05AtanH0 = N3.frac (1275730846630670773413561978776319423570900716602369934884824194078005036836698672716285958702655957811923763948714175887819) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanH0_exact : hsum (-q11EdgeS001G026082P05AtanDown ^ 2) 0 6 = q11EdgeS001G026082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge8 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (-7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P05AtanH0 = N3.frac (1275730846630670773413561978776319423570900716602369934884824194078005036836698672716285958702655957811923763948714175887819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41a67d3b595e8b0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P05AtanH1 = N3.frac (351206426238987644032981772204688024580388857984544005975537177690465848047175255470064588306764621) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_991a70687fb2bee7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-7069469226224985619081 : Int) * (351206426238987644032981772204688024580388857984544005975537177690465848047175255470064588306764621 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2482843022348978466118011365171454222303650848095703966352187409615536061637718625388491171012268748848306177795833333301 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH1) = N3.frac (-2482843022348978466118011365171454222303650848095703966352187409615536061637718625388491171012268748848306177795833333301) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2482843022348978466118011365171454222303650848095703966352187409615536061637718625388491171012268748848306177795833333301 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275730846630670773413561978776319423570900716602369934884824194078005036836698672716285958702655957811923763948714175887819 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH1)) = N3.frac (1275730846630670773413561978776319423570900716602369934884824194078005036836698672716285958702655957811923763948714175887819) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275730846630670773413561978776319423570900716602369934884824194078005036836698672716285958702655957811923763948714175887819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275730846630670773413561978776319423570900716602369934884824194078005036836698672716285958702655957811923763948714175887819 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P05AtanDown ^ 2)) * q11EdgeS001G026082P05AtanH1)) = q11EdgeS001G026082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P05AtanDown ^ 2) 0 5 q11EdgeS001G026082P05AtanH1 q11EdgeS001G026082P05AtanH0 q11EdgeS001G026082P05AtanH1_exact hBridge33
theorem q11EdgeS001G026082P05AtanP0_exact : (q11EdgeS001G026082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G026082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d8b1d6e4c2019fb : q11EdgeS001G026082P05AtanP1 = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanP1_exact : (q11EdgeS001G026082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G026082P05AtanP1 = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d8b1d6e4c2019fb
  have hBridge2 : q11EdgeS001G026082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge10 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7069469226224985619081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P05AtanP0 * (q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7069469226224985619081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7069469226224985619081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P05AtanP0 * (q11EdgeS001G026082P05AtanDown ^ 2)) = q11EdgeS001G026082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05AtanDown ^ 2) 0 q11EdgeS001G026082P05AtanP0 q11EdgeS001G026082P05AtanP1 q11EdgeS001G026082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_19670d5d8b8e8fda : q11EdgeS001G026082P05AtanP2 = N3.frac (49977395140542096896821994331405260831284561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanP2_exact : (q11EdgeS001G026082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G026082P05AtanP2 = N3.frac (49977395140542096896821994331405260831284561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19670d5d8b8e8fda
  have hBridge2 : q11EdgeS001G026082P05AtanP1 = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d8b1d6e4c2019fb
  have hBridge3 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge10 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7069469226224985619081 : Int) * (7069469226224985619081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (49977395140542096896821994331405260831284561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P05AtanP1 * (q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (49977395140542096896821994331405260831284561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49977395140542096896821994331405260831284561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (49977395140542096896821994331405260831284561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P05AtanP1 * (q11EdgeS001G026082P05AtanDown ^ 2)) = q11EdgeS001G026082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05AtanDown ^ 2) 1 q11EdgeS001G026082P05AtanP1 q11EdgeS001G026082P05AtanP2 q11EdgeS001G026082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_477984bf4563dfea : q11EdgeS001G026082P05AtanP3 = N3.frac (353313656952948494155343810798089322157377667327246623649062308441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanP3_exact : (q11EdgeS001G026082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G026082P05AtanP3 = N3.frac (353313656952948494155343810798089322157377667327246623649062308441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_477984bf4563dfea
  have hBridge2 : q11EdgeS001G026082P05AtanP2 = N3.frac (49977395140542096896821994331405260831284561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_19670d5d8b8e8fda
  have hBridge3 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge10 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49977395140542096896821994331405260831284561 : Int) * (7069469226224985619081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (353313656952948494155343810798089322157377667327246623649062308441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P05AtanP2 * (q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (353313656952948494155343810798089322157377667327246623649062308441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (353313656952948494155343810798089322157377667327246623649062308441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (353313656952948494155343810798089322157377667327246623649062308441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P05AtanP2 * (q11EdgeS001G026082P05AtanDown ^ 2)) = q11EdgeS001G026082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05AtanDown ^ 2) 2 q11EdgeS001G026082P05AtanP2 q11EdgeS001G026082P05AtanP3 q11EdgeS001G026082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3b024e4be3e2e2c9 : q11EdgeS001G026082P05AtanP4 = N3.frac (2497740025033880801233575110932505700047591206867148942194594061521020835415741356962721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanP4_exact : (q11EdgeS001G026082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G026082P05AtanP4 = N3.frac (2497740025033880801233575110932505700047591206867148942194594061521020835415741356962721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b024e4be3e2e2c9
  have hBridge2 : q11EdgeS001G026082P05AtanP3 = N3.frac (353313656952948494155343810798089322157377667327246623649062308441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_477984bf4563dfea
  have hBridge3 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge10 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (353313656952948494155343810798089322157377667327246623649062308441 : Int) * (7069469226224985619081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2497740025033880801233575110932505700047591206867148942194594061521020835415741356962721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P05AtanP3 * (q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (2497740025033880801233575110932505700047591206867148942194594061521020835415741356962721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2497740025033880801233575110932505700047591206867148942194594061521020835415741356962721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2497740025033880801233575110932505700047591206867148942194594061521020835415741356962721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P05AtanP3 * (q11EdgeS001G026082P05AtanDown ^ 2)) = q11EdgeS001G026082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05AtanDown ^ 2) 3 q11EdgeS001G026082P05AtanP3 q11EdgeS001G026082P05AtanP4 q11EdgeS001G026082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_98e94c915c04d494 : q11EdgeS001G026082P05AtanP5 = N3.frac (17657696242087445517508622194762381414372095818507277916042953064766292575779187512174547317932778794023279401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanP5_exact : (q11EdgeS001G026082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G026082P05AtanP5 = N3.frac (17657696242087445517508622194762381414372095818507277916042953064766292575779187512174547317932778794023279401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98e94c915c04d494
  have hBridge2 : q11EdgeS001G026082P05AtanP4 = N3.frac (2497740025033880801233575110932505700047591206867148942194594061521020835415741356962721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b024e4be3e2e2c9
  have hBridge3 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge10 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2497740025033880801233575110932505700047591206867148942194594061521020835415741356962721 : Int) * (7069469226224985619081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17657696242087445517508622194762381414372095818507277916042953064766292575779187512174547317932778794023279401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P05AtanP4 * (q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (17657696242087445517508622194762381414372095818507277916042953064766292575779187512174547317932778794023279401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17657696242087445517508622194762381414372095818507277916042953064766292575779187512174547317932778794023279401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17657696242087445517508622194762381414372095818507277916042953064766292575779187512174547317932778794023279401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P05AtanP4 * (q11EdgeS001G026082P05AtanDown ^ 2)) = q11EdgeS001G026082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05AtanDown ^ 2) 4 q11EdgeS001G026082P05AtanP4 q11EdgeS001G026082P05AtanP5 q11EdgeS001G026082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c03c2217b464e1bb : q11EdgeS001G026082P05AtanP6 = N3.frac (124830540189465769807549139973027769580621836840262836853113379724772733583647109712344317212988392373869000823085169724759819850481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanP6_exact : (q11EdgeS001G026082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G026082P05AtanP6 = N3.frac (124830540189465769807549139973027769580621836840262836853113379724772733583647109712344317212988392373869000823085169724759819850481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c03c2217b464e1bb
  have hBridge2 : q11EdgeS001G026082P05AtanP5 = N3.frac (17657696242087445517508622194762381414372095818507277916042953064766292575779187512174547317932778794023279401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98e94c915c04d494
  have hBridge3 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84080135741 : Int) * (84080135741 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7069469226224985619081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P05AtanDown ^ 2) = (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanDown) := pow_two q11EdgeS001G026082P05AtanDown
  have hBridge10 : (q11EdgeS001G026082P05AtanDown ^ 2) = N3.frac (7069469226224985619081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17657696242087445517508622194762381414372095818507277916042953064766292575779187512174547317932778794023279401 : Int) * (7069469226224985619081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (124830540189465769807549139973027769580621836840262836853113379724772733583647109712344317212988392373869000823085169724759819850481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P05AtanP5 * (q11EdgeS001G026082P05AtanDown ^ 2)) = N3.frac (124830540189465769807549139973027769580621836840262836853113379724772733583647109712344317212988392373869000823085169724759819850481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124830540189465769807549139973027769580621836840262836853113379724772733583647109712344317212988392373869000823085169724759819850481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (124830540189465769807549139973027769580621836840262836853113379724772733583647109712344317212988392373869000823085169724759819850481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P05AtanP5 * (q11EdgeS001G026082P05AtanDown ^ 2)) = q11EdgeS001G026082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P05AtanDown ^ 2) 5 q11EdgeS001G026082P05AtanP5 q11EdgeS001G026082P05AtanP6 q11EdgeS001G026082P05AtanP5_exact hBridge19
def q11EdgeS001G026082P05AtanSeries : QI := ⟨((1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757 : Rat) / (6435 * 2 ^ 520)), ((1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G026082P05AtanShifted : QI := ⟨((1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757 : Rat) / (6435 * 2 ^ 520)), ((1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G026082P05AtanPositive : QI := ⟨((629600213962878330098245906680686446632133447440854044779255361923709375527033503409955214544399532130005379356490624437891130375622237552383313258448823063387841992870187401 : Rat) / (122737884521484375 * 2 ^ 520)), ((629600213963261685102419127457772659111471415497853628835613870999258544324411394244495125919826068559965502439607638334967278551800627087107309511180289715241113185041919607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G026082P05AtanValue : QI := ⟨((1643192010373 : Rat) / 1099511627776), ((1643192010375 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b4fc5aeb4eab2877 : q11EdgeS001G026082P05AtanSeries.lo = N3.frac (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_725e5ac1d57bb781 : q11EdgeS001G026082P05AtanSeries.hi = N3.frac (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanSeries_exact : atser q11EdgeS001G026082P05AtanRatio = q11EdgeS001G026082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082P05AtanRatio q11EdgeS001G026082P05AtanDown q11EdgeS001G026082P05AtanUp q11EdgeS001G026082P05AtanH0 q11EdgeS001G026082P05AtanP6 q11EdgeS001G026082P05AtanSeries
    q11EdgeS001G026082P05AtanDown_exact q11EdgeS001G026082P05AtanUp_exact q11EdgeS001G026082P05AtanH0_exact q11EdgeS001G026082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P05AtanDown = N3.frac (84080135741) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082P05AtanUp = N3.frac (42040067871) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G026082P05AtanH0 = N3.frac (1275730846630670773413561978776319423570900716602369934884824194078005036836698672716285958702655957811923763948714175887819) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41a67d3b595e8b0f
  have hBridge7 : q11EdgeS001G026082P05AtanP6 = N3.frac (124830540189465769807549139973027769580621836840262836853113379724772733583647109712344317212988392373869000823085169724759819850481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c03c2217b464e1bb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84080135741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84080135741 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (84080135741 : Int) * (1275730846630670773413561978776319423570900716602369934884824194078005036836698672716285958702655957811923763948714175887819 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (107263622753687651122493745105829498210216207189561436447413349438999591839711329652299856589091633190048919421151530071058770708438879 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanH0) = N3.frac (107263622753687651122493745105829498210216207189561436447413349438999591839711329652299856589091633190048919421151530071058770708438879) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84080135741 : Int) * (124830540189465769807549139973027769580621836840262836853113379724772733583647109712344317212988392373869000823085169724759819850481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10495768763752637783691791135459983945101154684718053856727510245722168660088678362456229654598026839052274810557041796861829261651148804141421 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanP6) = N3.frac (10495768763752637783691791135459983945101154684718053856727510245722168660088678362456229654598026839052274810557041796861829261651148804141421) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10495768763752637783691791135459983945101154684718053856727510245722168660088678362456229654598026839052274810557041796861829261651148804141421 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10495768763752637783691791135459983945101154684718053856727510245722168660088678362456229654598026839052274810557041796861829261651148804141421 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanP6) / (13 : Rat)) = N3.frac (10495768763752637783691791135459983945101154684718053856727510245722168660088678362456229654598026839052274810557041796861829261651148804141421) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((107263622753687651122493745105829498210216207189561436447413349438999591839711329652299856589091633190048919421151530071058770708438879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10495768763752637783691791135459983945101154684718053856727510245722168660088678362456229654598026839052274810557041796861829261651148804141421 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanH0) - ((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanP6) / (13 : Rat))) = N3.frac (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((107263622753687651122493745105829498210216207189561436447413349438999591839711329652299856589091633190048919421151530071058770708438879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10495768763752637783691791135459983945101154684718053856727510245722168660088678362456229654598026839052274810557041796861829261651148804141421 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1685758919680376196228566672000097352029821374637578974263240592808541795999330475117579984808193182192722738099332015060785123329821826480965589728418287620547 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanH0) + ((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanP6) / (13 : Rat))) = N3.frac (1685758919680376196228566672000097352029821374637578974263240592808541795999330475117579984808193182192722738099332015060785123329821826480965589728418287620547) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42040067871 : Int) * 1099511627776 - (84080135741 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G026082P05AtanUp - q11EdgeS001G026082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1685758919680376196228566672000097352029821374637578974263240592808541795999330475117579984808193182192722738099332015060785123329821826480965589728418287620547 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanH0) + ((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P05AtanUp - q11EdgeS001G026082P05AtanDown)) = N3.frac (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082P05AtanSeries.lo = N3.frac (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4fc5aeb4eab2877
  have hBridge52 : q11EdgeS001G026082P05AtanSeries.hi = N3.frac (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_725e5ac1d57bb781
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanH0) - ((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanP6) / (13 : Rat))) = q11EdgeS001G026082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanH0) + ((q11EdgeS001G026082P05AtanDown * q11EdgeS001G026082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P05AtanUp - q11EdgeS001G026082P05AtanDown)) = q11EdgeS001G026082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c217dfc0ddd02fea : q11EdgeS001G026082P05AtanShifted.lo = N3.frac (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55b253795f75d17a : q11EdgeS001G026082P05AtanShifted.hi = N3.frac (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanShifted_exact : atanS q11EdgeS001G026082P05AtanReduced = q11EdgeS001G026082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082P05AtanReduced q11EdgeS001G026082P05AtanRatio q11EdgeS001G026082P05AtanIndex q11EdgeS001G026082P05AtanSeries q11EdgeS001G026082P05AtanShifted
    q11EdgeS001G026082P05AtanIndex_exact q11EdgeS001G026082P05AtanRatio_exact q11EdgeS001G026082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P05AtanSeries.lo = N3.frac (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4fc5aeb4eab2877
  have hBridge5 : q11EdgeS001G026082P05AtanSeries.hi = N3.frac (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_725e5ac1d57bb781
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082P05AtanSeries.lo) = N3.frac (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082P05AtanSeries.hi) = N3.frac (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082P05AtanShifted.lo = N3.frac (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c217dfc0ddd02fea
  have hBridge17 : q11EdgeS001G026082P05AtanShifted.hi = N3.frac (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55b253795f75d17a
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082P05AtanSeries.lo) = q11EdgeS001G026082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082P05AtanSeries.hi) = q11EdgeS001G026082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d15d6c8b03e5cfcf : q11EdgeS001G026082P05AtanPositive.lo = N3.frac (629600213962878330098245906680686446632133447440854044779255361923709375527033503409955214544399532130005379356490624437891130375622237552383313258448823063387841992870187401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b43fbbda6b62a488 : q11EdgeS001G026082P05AtanPositive.hi = N3.frac (629600213963261685102419127457772659111471415497853628835613870999258544324411394244495125919826068559965502439607638334967278551800627087107309511180289715241113185041919607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P05AtanPositive_exact : atanP q11EdgeS001G026082P05AtanMagnitude = q11EdgeS001G026082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082P05AtanMagnitude q11EdgeS001G026082P05AtanReduced q11EdgeS001G026082P05AtanShifted q11EdgeS001G026082P05AtanPositive
    q11EdgeS001G026082P05AtanReduced_exact q11EdgeS001G026082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P05AtanMagnitude = N3.frac (3821820785122416057053) (292256309325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (292256309325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292256309324999999999 rfl
  have hInt7 : (1 : Int) * 292256309325000000000 < (3821820785122416057053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3529564475797416057052 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082P05AtanShifted.lo = N3.frac (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c217dfc0ddd02fea
  have hBridge24 : q11EdgeS001G026082P05AtanShifted.hi = N3.frac (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55b253795f75d17a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1685758919700464648149850082009037930203540399815071203311289682164320471034519742256885176573667351965936308933745501362551374948154034204461809844364264903107 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (629600213962878330098245906680686446632133447440854044779255361923709375527033503409955214544399532130005379356490624437891130375622237552383313258448823063387841992870187401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P05AtanShifted.hi) = N3.frac (629600213962878330098245906680686446632133447440854044779255361923709375527033503409955214544399532130005379356490624437891130375622237552383313258448823063387841992870187401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1685758919680365805417490556888691497156597269253473324120102721935223635764187210170606497016614350525364686052761353308722671858442933269996555091102187613757 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (629600213963261685102419127457772659111471415497853628835613870999258544324411394244495125919826068559965502439607638334967278551800627087107309511180289715241113185041919607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P05AtanShifted.lo) = N3.frac (629600213963261685102419127457772659111471415497853628835613870999258544324411394244495125919826068559965502439607638334967278551800627087107309511180289715241113185041919607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082P05AtanPositive.lo = N3.frac (629600213962878330098245906680686446632133447440854044779255361923709375527033503409955214544399532130005379356490624437891130375622237552383313258448823063387841992870187401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d15d6c8b03e5cfcf
  have hBridge46 : q11EdgeS001G026082P05AtanPositive.hi = N3.frac (629600213963261685102419127457772659111471415497853628835613870999258544324411394244495125919826068559965502439607638334967278551800627087107309511180289715241113185041919607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b43fbbda6b62a488
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (629600213962878330098245906680686446632133447440854044779255361923709375527033503409955214544399532130005379356490624437891130375622237552383313258448823063387841992870187401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (629600213962878330098245906680686446632133447440854044779255361923709375527033503409955214544399532130005379356490624437891130375622237552383313258448823063387841992870187401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P05AtanShifted.hi) = q11EdgeS001G026082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (629600213963261685102419127457772659111471415497853628835613870999258544324411394244495125919826068559965502439607638334967278551800627087107309511180289715241113185041919607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (629600213963261685102419127457772659111471415497853628835613870999258544324411394244495125919826068559965502439607638334967278551800627087107309511180289715241113185041919607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P05AtanShifted.lo) = q11EdgeS001G026082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082P05AtanValue_exact : atanI q11EdgeS001G026082P05AtanArgument = q11EdgeS001G026082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082P05AtanArgument q11EdgeS001G026082P05AtanMagnitude q11EdgeS001G026082P05AtanPositive q11EdgeS001G026082P05AtanValue
    q11EdgeS001G026082P05AtanMagnitude_exact q11EdgeS001G026082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P05AtanArgument = N3.frac (3821820785122416057053) (292256309325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (292256309325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292256309324999999999 rfl
  have hInt7 : (0 : Int) * 292256309325000000000 ≤ (3821820785122416057053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3821820785122416057053 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P05AtanPositive.lo = N3.frac (629600213962878330098245906680686446632133447440854044779255361923709375527033503409955214544399532130005379356490624437891130375622237552383313258448823063387841992870187401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d15d6c8b03e5cfcf
  have hBridge10 : q11EdgeS001G026082P05AtanPositive.hi = N3.frac (629600213963261685102419127457772659111471415497853628835613870999258544324411394244495125919826068559965502439607638334967278551800627087107309511180289715241113185041919607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b43fbbda6b62a488
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1643192010373 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (629600213962878330098245906680686446632133447440854044779255361923709375527033503409955214544399532130005379356490624437891130375622237552383313258448823063387841992870187401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40151111088554671027912866435727918645167066893454793734476916468784878302239990596181605517945935759235362637823568830404285664606312414215565598911161188587535535676850176 rfl
  have hInt13 : (629600213962878330098245906680686446632133447440854044779255361923709375527033503409955214544399532130005379356490624437891130375622237552383313258448823063387841992870187401 : Int) * 1099511627776 < ((1643192010373 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 381134260147678787642784647545984092245114764432287644672022682605187541295041624617295255364397929266083753609393412308481975252849137671747815901841530011412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G026082P05AtanPositive.lo) = N3.frac (1643192010373) 1099511627776 := root129_rdn_cert (1643192010373 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1643192010375 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (629600213963261685102419127457772659111471415497853628835613870999258544324411394244495125919826068559965502439607638334967278551800627087107309511180289715241113185041919607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40369024506894462039900477897509932946789851929393592013512862923565530783567415816714861046820816621215940245215595905592729025735257056751368693209365603696921888300204031 rfl
  have hInt17 : (629600213963261685102419127457772659111471415497853628835613870999258544324411394244495125919826068559965502439607638334967278551800627087107309511180289715241113185041919607 : Int) * 1099511627776 ≤ (1643192010375 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 380916346729338996630797036084202077943491979396348846392986736150406888813714199396761999835523048404103176002001385233293531891720193029212012807543325596303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G026082P05AtanPositive.hi) = N3.frac (1643192010375) 1099511627776 := root129_rup_cert (1643192010375 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082P05AtanValue.lo = N3.frac (1643192010373) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G026082P05AtanValue.hi = N3.frac (1643192010375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643192010373 : Int) * 1099511627776 = (1643192010373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082P05AtanPositive.lo) = q11EdgeS001G026082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643192010375 : Int) * 1099511627776 = (1643192010375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082P05AtanPositive.hi) = q11EdgeS001G026082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082P05 : EV := ⟨⟨((-772806118641 : Rat) / 1099511627776), ((-772806118639 : Rat) / 1099511627776)⟩, ⟨((116754101261 : Rat) / 274877906944), ((467016405045 : Rat) / 1099511627776)⟩, ⟨((1643192010373 : Rat) / 1099511627776), ((1643192010375 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G026082P05AtU_exact : edge q11EdgeS001G026082P05U q11EdgeS001G026082Y = q11EdgeS001G026082P05 := by
  refine q11Edge082_exact q11EdgeS001G026082P05U q11EdgeS001G026082Y q11EdgeS001G026082P05LogArgument q11EdgeS001G026082P05AtanArgument q11EdgeS001G026082P05LogValue q11EdgeS001G026082P05AtanValue q11EdgeS001G026082P05
    q11EdgeS001G026082P05LogArgument_exact q11EdgeS001G026082P05AtanArgument_exact q11EdgeS001G026082P05LogValue_exact q11EdgeS001G026082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P05U = N3.frac (3821820785122416057053) (2506515035971111922500) := rfl
  have hBridge5 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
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
  have hInt17 : 0 < (2506515035971111922500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506515035971111922499 rfl
  have hInt18 : (0 : Int) * 2506515035971111922500 ≤ (3821820785122416057053 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3821820785122416057053 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082P05LogValue.lo = N3.frac (116754101261) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G026082P05LogValue.hi = N3.frac (467016405045) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (116754101261 : Int) * (274877906944 : Int) = (116754101261 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.lo) = N3.frac (116754101261) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (467016405045 : Int) * (1099511627776 : Int) = (467016405045 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.hi) = N3.frac (467016405045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082P05AtanValue.lo = N3.frac (1643192010373) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G026082P05AtanValue.hi = N3.frac (1643192010375) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((116754101261 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158123805683 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.lo) - (1 : Rat)) = N3.frac (-158123805683) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688985606811404115705163939840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3821820785122416057053 : Int) * (-158123805683 : Int) * (688985606811404115705163939840000 : Int) = (-604320847181947413972927613632199 : Int) * 2506515035971111922500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.lo) - (1 : Rat))) = N3.frac (-604320847181947413972927613632199) (688985606811404115705163939840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (1643192010373 : Int) * (8612320085142551446314549248 : Int) = (1500728851449812801963203125 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082P05AtanValue.lo) = N3.frac (1500728851449812801963203125) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688985606811404115705163939840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688985606811404115705163939840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-604320847181947413972927613632199 : Int) * 8612320085142551446314549248 + (1500728851449812801963203125 : Int) * 688985606811404115705163939840000) * (688985606811404115705163939840000 : Int) = (-484262539065962389815871363632199 : Int) * 688985606811404115705163939840000 * 8612320085142551446314549248 := rfl
  have hBridge57 : ((q11EdgeS001G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P05AtanValue.lo)) = N3.frac (-484262539065962389815871363632199) (688985606811404115705163939840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((467016405045 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632495222731 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.hi) - (1 : Rat)) = N3.frac (-632495222731) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2506515035971111922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2755942427245616462820655759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3821820785122416057053 : Int) * (-632495222731 : Int) * (2755942427245616462820655759360000 : Int) = (-2417283388723967835106588038471743 : Int) * 2506515035971111922500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2417283388723967835106588038471743) (2755942427245616462820655759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (1643192010375 : Int) * (8612320085142551446314549248 : Int) = (1500728851451639403896484375 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082P05AtanValue.hi) = N3.frac (1500728851451639403896484375) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2755942427245616462820655759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2755942427245616462820655759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2417283388723967835106588038471743 : Int) * 8612320085142551446314549248 + (1500728851451639403896484375 : Int) * 2755942427245616462820655759360000) * (2755942427245616462820655759360000 : Int) = (-1937050156259443225859713038471743 : Int) * 2755942427245616462820655759360000 * 8612320085142551446314549248 := rfl
  have hBridge77 : ((q11EdgeS001G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P05AtanValue.hi)) = N3.frac (-1937050156259443225859713038471743) (2755942427245616462820655759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688985606811404115705163939840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-772806118641 : Int) * 688985606811404115705163939840000 ≤ (-484262539065962389815871363632199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80248890996847121282096301080576 rfl
  have hInt80 : (-484262539065962389815871363632199 : Int) * 1099511627776 < ((-772806118641 : Int)+1) * 688985606811404115705163939840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 608736715814556994423067638759423 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P05AtanValue.lo))) = N3.frac (-772806118641) 1099511627776 := root129_rdn_cert (-772806118641 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2755942427245616462820655759360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-772806118639 : Int)-1) * 2755942427245616462820655759360000 < (-1937050156259443225859713038471743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2409867950047343860246393160466431 rfl
  have hInt84 : (-1937050156259443225859713038471743 : Int) * 1099511627776 ≤ (-772806118639 : Int) * 2755942427245616462820655759360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346074477198272602574262598893568 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P05AtanValue.hi))) = N3.frac (-772806118639) 1099511627776 := root129_rup_cert (-772806118639 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082P05.g.lo = N3.frac (-772806118641) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-772806118641 : Int) * 1099511627776 = (-772806118641 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P05AtanValue.lo))) = q11EdgeS001G026082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082P05.g.hi = N3.frac (-772806118639) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-772806118639 : Int) * 1099511627776 = (-772806118639 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P05AtanValue.hi))) = q11EdgeS001G026082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082P05.l.lo = N3.frac (116754101261) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (116754101261 : Int) * 274877906944 = (116754101261 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.lo) = q11EdgeS001G026082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082P05.l.hi = N3.frac (467016405045) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (467016405045 : Int) * 1099511627776 = (467016405045 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P05LogValue.hi) = q11EdgeS001G026082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082P05.a.lo = N3.frac (1643192010373) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1643192010373 : Int) * 1099511627776 = (1643192010373 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G026082P05AtanValue.lo = q11EdgeS001G026082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082P05.a.hi = N3.frac (1643192010375) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1643192010375 : Int) * 1099511627776 = (1643192010375 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G026082P05AtanValue.hi = q11EdgeS001G026082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082P05_exact : edge (q11EdgeS001G026082X - pinnedEdge 5) q11EdgeS001G026082Y = q11EdgeS001G026082P05 := by
  rw [q11EdgeS001G026082P05U_exact]
  exact q11EdgeS001G026082P05AtU_exact

end Li2Lean.P0.Q11Data
end
