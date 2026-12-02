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
def q11EdgeS001G004082F04U : Rat := ((2159834734642664852861 : Rat) / 312864323564914445000)
def q11EdgeS001G004082F04LogArgument : Rat := ((4665483127596065449793548511050850779885321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082F04AtanArgument : Rat := ((2159834734642664852861 : Rat) / 24434537587500000000)
theorem q11EdgeS001G004082F04U_exact : q11EdgeS001G004082X + frequencyEdge 4 = q11EdgeS001G004082F04U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 2 + (9 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (2159834734642664852861 : Int) * 312864323564914445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G004082X + frequencyEdge 4) = N3.frac (2159834734642664852861) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082F04U = N3.frac (2159834734642664852861) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2159834734642664852861 : Int) * 312864323564914445000 = (2159834734642664852861 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X + frequencyEdge 4) = q11EdgeS001G004082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082F04LogArgument_exact : q11EdgeS001G004082F04U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082F04LogArgument := by
  have hBridge1 : q11EdgeS001G004082F04U = N3.frac (2159834734642664852861) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2159834734642664852861 : Int) * (2159834734642664852861 : Int) * (97884084959731480094819800169658025000000 : Int) = (4664886080968950499473392261050850779885321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082F04U * q11EdgeS001G004082F04U) = N3.frac (4664886080968950499473392261050850779885321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04U ^ 2) = (q11EdgeS001G004082F04U * q11EdgeS001G004082F04U) := pow_two q11EdgeS001G004082F04U
  have hBridge8 : (q11EdgeS001G004082F04U ^ 2) = N3.frac (4664886080968950499473392261050850779885321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4664886080968950499473392261050850779885321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (4665483127596065449793548511050850779885321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082F04U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (4665483127596065449793548511050850779885321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082F04LogArgument = N3.frac (4665483127596065449793548511050850779885321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4665483127596065449793548511050850779885321 : Int) * 97884084959731480094819800169658025000000 = (4665483127596065449793548511050850779885321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082F04U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082F04AtanArgument_exact : q11EdgeS001G004082F04U / q11EdgeS001G004082Y = q11EdgeS001G004082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G004082F04U = N3.frac (2159834734642664852861) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2159834734642664852861 : Int) * 62572864712982889 * (24434537587500000000 : Int) = (2159834734642664852861 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082F04U / q11EdgeS001G004082Y) = N3.frac (2159834734642664852861) (24434537587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082F04AtanArgument = N3.frac (2159834734642664852861) (24434537587500000000) := rfl
  have hInt10 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2159834734642664852861 : Int) * 24434537587500000000 = (2159834734642664852861 : Int) * 24434537587500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082F04U / q11EdgeS001G004082Y) = q11EdgeS001G004082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082F04LogK : Int := 6
def q11EdgeS001G004082F04LogDown : Rat := ((818850069909 : Rat) / 1099511627776)
def q11EdgeS001G004082F04LogUp : Rat := ((409425034955 : Rat) / 549755813888)
def q11EdgeS001G004082F04LogY : Rat := ((-280661557867 : Rat) / 1918361697685)
theorem q11EdgeS001G004082F04LogK_exact : logRed q11EdgeS001G004082F04LogArgument = q11EdgeS001G004082F04LogK := by
  have hBridge1 : q11EdgeS001G004082F04LogArgument = N3.frac (4665483127596065449793548511050850779885321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-40725702395995496212376608131692051590919 : Int) * 4665483127596065449793548511050850779885321 + (1941123293599585735008776890703786051631057 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082F04LogArgument.num = (4665483127596065449793548511050850779885321 : Int) ∧ q11EdgeS001G004082F04LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (-40725702395995496212376608131692051590919) (1941123293599585735008776890703786051631057) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4665483127596065449793548511050850779885321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4665483127596065449793548511050850779885321 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4665483127596065449793548511050850779885321 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3132290718711407363034233605429056800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4665483127596065449793548511050850779885321 : Int) * 1 * (3132290718711407363034233605429056800000000 : Int) = (4665483127596065449793548511050850779885321 : Int) * 97884084959731480094819800169658025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082F04LogArgument / pow2z (5 : Int)) = N3.frac (4665483127596065449793548511050850779885321) (3132290718711407363034233605429056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3132290718711407363034233605429056800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3132290718711407363034233605429056799999999 rfl
  have hInt41 : (4 : Int) * 3132290718711407363034233605429056800000000 < (4665483127596065449793548511050850779885321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1467286507942566897243711111436325139655962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G004082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G004082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4665483127596065449793548511050850779885321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G004082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G004082F04LogDown_exact : rdn (q11EdgeS001G004082F04LogArgument / pow2z q11EdgeS001G004082F04LogK) = q11EdgeS001G004082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G004082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F04LogArgument = N3.frac (4665483127596065449793548511050850779885321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6264581437422814726068467210858113600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4665483127596065449793548511050850779885321 : Int) * 1 * (6264581437422814726068467210858113600000000 : Int) = (4665483127596065449793548511050850779885321 : Int) * 97884084959731480094819800169658025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F04LogArgument / pow2z q11EdgeS001G004082F04LogK) = N3.frac (4665483127596065449793548511050850779885321) (6264581437422814726068467210858113600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6264581437422814726068467210858113600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818850069909 : Int) * 6264581437422814726068467210858113600000000 ≤ (4665483127596065449793548511050850779885321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317881282819066197101500061524708918276096 rfl
  have hInt18 : (4665483127596065449793548511050850779885321 : Int) * 1099511627776 < ((818850069909 : Int)+1) * 6264581437422814726068467210858113600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5946700154603748528966967149333404681723903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082F04LogArgument / pow2z q11EdgeS001G004082F04LogK)) = N3.frac (818850069909) 1099511627776 := root129_rdn_cert (818850069909 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082F04LogDown = N3.frac (818850069909) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818850069909 : Int) * 1099511627776 = (818850069909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082F04LogArgument / pow2z q11EdgeS001G004082F04LogK)) = q11EdgeS001G004082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082F04LogUp_exact : rup (q11EdgeS001G004082F04LogArgument / pow2z q11EdgeS001G004082F04LogK) = q11EdgeS001G004082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G004082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F04LogArgument = N3.frac (4665483127596065449793548511050850779885321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6264581437422814726068467210858113600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4665483127596065449793548511050850779885321 : Int) * 1 * (6264581437422814726068467210858113600000000 : Int) = (4665483127596065449793548511050850779885321 : Int) * 97884084959731480094819800169658025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F04LogArgument / pow2z q11EdgeS001G004082F04LogK) = N3.frac (4665483127596065449793548511050850779885321) (6264581437422814726068467210858113600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6264581437422814726068467210858113600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818850069910 : Int)-1) * 6264581437422814726068467210858113600000000 < (4665483127596065449793548511050850779885321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317881282819066197101500061524708918276095 rfl
  have hInt18 : (4665483127596065449793548511050850779885321 : Int) * 1099511627776 ≤ (818850069910 : Int) * 6264581437422814726068467210858113600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5946700154603748528966967149333404681723904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082F04LogArgument / pow2z q11EdgeS001G004082F04LogK)) = N3.frac (818850069910) 1099511627776 := root129_rup_cert (818850069910 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082F04LogUp = N3.frac (409425034955) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818850069910 : Int) * 549755813888 = (409425034955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082F04LogArgument / pow2z q11EdgeS001G004082F04LogK)) = q11EdgeS001G004082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082F04LogY_exact : logCoordinate q11EdgeS001G004082F04LogDown = q11EdgeS001G004082F04LogY := by
  have hBridge1 : q11EdgeS001G004082F04LogDown = N3.frac (818850069909) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818850069909 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280661557867 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082F04LogDown - (1 : Rat)) = N3.frac (-280661557867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818850069909 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918361697685 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082F04LogDown + (1 : Rat)) = N3.frac (1918361697685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280661557867 : Int) * 1099511627776 * (1918361697685 : Int) = (-280661557867 : Int) * 1099511627776 * (1918361697685 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082F04LogDown - (1 : Rat)) / (q11EdgeS001G004082F04LogDown + (1 : Rat))) = N3.frac (-280661557867) (1918361697685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082F04LogDown = ((q11EdgeS001G004082F04LogDown - (1 : Rat)) / (q11EdgeS001G004082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082F04LogDown = N3.frac (-280661557867) (1918361697685) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt23 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280661557867 : Int) * 1918361697685 = (-280661557867 : Int) * 1918361697685 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082F04LogDown = q11EdgeS001G004082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082F04LogH0 : Rat := ((471157297140803047000775283206781837899419638701606818932260262913399030386833309928822785247017130122411384627213754198947612 : Rat) / 467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125)
def q11EdgeS001G004082F04LogH1 : Rat := ((42922355504181814395811784429268012194853198907463993993186848362889904323828595330212061624094887783 : Rat) / 127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125)
def q11EdgeS001G004082F04LogH2 : Rat := ((7015305912861306220388670249819356885707010822729472206685462527590937922272 : Rat) / 34539512418730908052721816296840122464959286799465859133476520373165444328125)
def q11EdgeS001G004082F04LogH3 : Rat := ((1363491027682799872953090964570473349097399866204223 : Rat) / 9385452438239870274015494732442965737210050422233125)
def q11EdgeS001G004082F04LogH4 : Rat := ((41190165825172611184258676 : Rat) / 364331048711342658101563275)
def q11EdgeS001G004082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082F04LogP1 : Rat := ((78770910064331389589689 : Rat) / 3680111603144875334359225)
def q11EdgeS001G004082F04LogP2 : Rat := ((6204856272362984203227185980520346243775116721 : Rat) / 13543221411601544406948765847681047239841342600625)
def q11EdgeS001G004082F04LogP3 : Rat := ((488762175392407142209238952796948895642284669759434428444560273089769 : Rat) / 49840566260794961115038695955036251753188004039633274362880981779459515625)
def q11EdgeS001G004082F04LogP4 : Rat := ((38500241360682267604194012676076755481794864170564348275341814523160416356918464337173791841 : Rat) / 183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625)
def q11EdgeS001G004082F04LogP5 : Rat := ((3032699049677354466316991285432970021333657775742002615668474387348975420606673750048553743118391990052073285927449 : Rat) / 675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625)
def q11EdgeS001G004082F04LogP6 : Rat := ((238888464094318161777427236584340034163970338607209967332942839830283182728831052900353634341933091521449716511460862743913991301932473361 : Rat) / 2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625)
theorem q11EdgeS001G004082F04LogH6_exact : hsum (q11EdgeS001G004082F04LogY ^ 2) 6 0 = q11EdgeS001G004082F04LogH6 := by
  have hBridge1 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt2 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge6 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge8 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082F04LogH5_exact : hsum (q11EdgeS001G004082F04LogY ^ 2) 5 1 = q11EdgeS001G004082F04LogH5 := by
  have hBridge1 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt2 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge6 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge8 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78770910064331389589689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3680111603144875334359225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH6)) = q11EdgeS001G004082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 5 0 q11EdgeS001G004082F04LogH6 q11EdgeS001G004082F04LogH5 q11EdgeS001G004082F04LogH6_exact hBridge32
theorem q11EdgeS001G004082F04LogH4_exact : hsum (q11EdgeS001G004082F04LogY ^ 2) 4 2 = q11EdgeS001G004082F04LogH4 := by
  have hBridge1 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt2 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge6 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge8 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F04LogH4 = N3.frac (41190165825172611184258676) (364331048711342658101563275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40481227634593628677951475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78770910064331389589689 : Int) * (1 : Int) * (40481227634593628677951475 : Int) = (78770910064331389589689 : Int) * 3680111603144875334359225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH5) = N3.frac (78770910064331389589689) (40481227634593628677951475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40481227634593628677951475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364331048711342658101563275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40481227634593628677951475 + (78770910064331389589689 : Int) * 9) * (364331048711342658101563275 : Int) = (41190165825172611184258676 : Int) * 9 * 40481227634593628677951475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH5)) = N3.frac (41190165825172611184258676) (364331048711342658101563275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364331048711342658101563275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364331048711342658101563275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41190165825172611184258676 : Int) * 364331048711342658101563275 = (41190165825172611184258676 : Int) * 364331048711342658101563275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH5)) = q11EdgeS001G004082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 4 1 q11EdgeS001G004082F04LogH5 q11EdgeS001G004082F04LogH4 q11EdgeS001G004082F04LogH5_exact hBridge32
theorem q11EdgeS001G004082F04LogH3_exact : hsum (q11EdgeS001G004082F04LogY ^ 2) 3 3 = q11EdgeS001G004082F04LogH3 := by
  have hBridge1 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt2 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge6 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge8 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F04LogH3 = N3.frac (1363491027682799872953090964570473349097399866204223) (9385452438239870274015494732442965737210050422233125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F04LogH4 = N3.frac (41190165825172611184258676) (364331048711342658101563275) := rfl
  have hInt19 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364331048711342658101563275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1340778919748552896287927818920423676744292917461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78770910064331389589689 : Int) * (41190165825172611184258676 : Int) * (1340778919748552896287927818920423676744292917461875 : Int) = (3244586847749568095023306521435667479015278391764 : Int) * 3680111603144875334359225 * 364331048711342658101563275 := rfl
  have hBridge23 : ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH4) = N3.frac (3244586847749568095023306521435667479015278391764) (1340778919748552896287927818920423676744292917461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1340778919748552896287927818920423676744292917461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9385452438239870274015494732442965737210050422233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1340778919748552896287927818920423676744292917461875 + (3244586847749568095023306521435667479015278391764 : Int) * 7) * (9385452438239870274015494732442965737210050422233125 : Int) = (1363491027682799872953090964570473349097399866204223 : Int) * 7 * 1340778919748552896287927818920423676744292917461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH4)) = N3.frac (1363491027682799872953090964570473349097399866204223) (9385452438239870274015494732442965737210050422233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9385452438239870274015494732442965737210050422233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9385452438239870274015494732442965737210050422233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1363491027682799872953090964570473349097399866204223 : Int) * 9385452438239870274015494732442965737210050422233125 = (1363491027682799872953090964570473349097399866204223 : Int) * 9385452438239870274015494732442965737210050422233125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH4)) = q11EdgeS001G004082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 3 2 q11EdgeS001G004082F04LogH4 q11EdgeS001G004082F04LogH3 q11EdgeS001G004082F04LogH4_exact hBridge32
theorem q11EdgeS001G004082F04LogH2_exact : hsum (q11EdgeS001G004082F04LogY ^ 2) 2 4 = q11EdgeS001G004082F04LogH2 := by
  have hBridge1 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt2 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge6 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge8 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F04LogH2 = N3.frac (7015305912861306220388670249819356885707010822729472206685462527590937922272) (34539512418730908052721816296840122464959286799465859133476520373165444328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F04LogH3 = N3.frac (1363491027682799872953090964570473349097399866204223) (9385452438239870274015494732442965737210050422233125) := rfl
  have hInt19 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9385452438239870274015494732442965737210050422233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34539512418730908052721816296840122464959286799465859133476520373165444328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78770910064331389589689 : Int) * (1363491027682799872953090964570473349097399866204223 : Int) * (34539512418730908052721816296840122464959286799465859133476520373165444328125 : Int) = (107403429115124609844306990451332392715153462836300379990158452957849056647 : Int) * 3680111603144875334359225 * 9385452438239870274015494732442965737210050422233125 := rfl
  have hBridge23 : ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH3) = N3.frac (107403429115124609844306990451332392715153462836300379990158452957849056647) (34539512418730908052721816296840122464959286799465859133476520373165444328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34539512418730908052721816296840122464959286799465859133476520373165444328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34539512418730908052721816296840122464959286799465859133476520373165444328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34539512418730908052721816296840122464959286799465859133476520373165444328125 + (107403429115124609844306990451332392715153462836300379990158452957849056647 : Int) * 5) * (34539512418730908052721816296840122464959286799465859133476520373165444328125 : Int) = (7015305912861306220388670249819356885707010822729472206685462527590937922272 : Int) * 5 * 34539512418730908052721816296840122464959286799465859133476520373165444328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH3)) = N3.frac (7015305912861306220388670249819356885707010822729472206685462527590937922272) (34539512418730908052721816296840122464959286799465859133476520373165444328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34539512418730908052721816296840122464959286799465859133476520373165444328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34539512418730908052721816296840122464959286799465859133476520373165444328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7015305912861306220388670249819356885707010822729472206685462527590937922272 : Int) * 34539512418730908052721816296840122464959286799465859133476520373165444328125 = (7015305912861306220388670249819356885707010822729472206685462527590937922272 : Int) * 34539512418730908052721816296840122464959286799465859133476520373165444328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH3)) = q11EdgeS001G004082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 2 3 q11EdgeS001G004082F04LogH3 q11EdgeS001G004082F04LogH2 q11EdgeS001G004082F04LogH3_exact hBridge32
theorem q11EdgeS001G004082F04LogH1_exact : hsum (q11EdgeS001G004082F04LogY ^ 2) 1 5 = q11EdgeS001G004082F04LogH1 := by
  have hBridge1 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt2 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge6 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge8 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F04LogH1 = N3.frac (42922355504181814395811784429268012194853198907463993993186848362889904323828595330212061624094887783) (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F04LogH2 = N3.frac (7015305912861306220388670249819356885707010822729472206685462527590937922272) (34539512418730908052721816296840122464959286799465859133476520373165444328125) := rfl
  have hInt19 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34539512418730908052721816296840122464959286799465859133476520373165444328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78770910064331389589689 : Int) * (7015305912861306220388670249819356885707010822729472206685462527590937922272 : Int) * (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 : Int) = (552602031135770172539805631229412158330538034376222205380223190406728914486394280305104388254653408 : Int) * 3680111603144875334359225 * 34539512418730908052721816296840122464959286799465859133476520373165444328125 := rfl
  have hBridge23 : ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH2) = N3.frac (552602031135770172539805631229412158330538034376222205380223190406728914486394280305104388254653408) (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 + (552602031135770172539805631229412158330538034376222205380223190406728914486394280305104388254653408 : Int) * 3) * (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 : Int) = (42922355504181814395811784429268012194853198907463993993186848362889904323828595330212061624094887783 : Int) * 3 * 127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH2)) = N3.frac (42922355504181814395811784429268012194853198907463993993186848362889904323828595330212061624094887783) (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42922355504181814395811784429268012194853198907463993993186848362889904323828595330212061624094887783 : Int) * 127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 = (42922355504181814395811784429268012194853198907463993993186848362889904323828595330212061624094887783 : Int) * 127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH2)) = q11EdgeS001G004082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 1 4 q11EdgeS001G004082F04LogH2 q11EdgeS001G004082F04LogH1 q11EdgeS001G004082F04LogH2_exact hBridge32
theorem q11EdgeS001G004082F04LogH0_exact : hsum (q11EdgeS001G004082F04LogY ^ 2) 0 6 = q11EdgeS001G004082F04LogH0 := by
  have hBridge1 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt2 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge6 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge8 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F04LogH0 = N3.frac (471157297140803047000775283206781837899419638701606818932260262913399030386833309928822785247017130122411384627213754198947612) (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F04LogH1 = N3.frac (42922355504181814395811784429268012194853198907463993993186848362889904323828595330212061624094887783) (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125) := rfl
  have hInt19 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78770910064331389589689 : Int) * (42922355504181814395811784429268012194853198907463993993186848362889904323828595330212061624094887783 : Int) * (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 : Int) = (3381033005169165099455846771745509778634922620426414379059091057189749638966356161675738713431648377523832935930410868869487 : Int) * 3680111603144875334359225 * 127109260419138132669815936394115800109567982619263315363419875517449526228026603149720871707520703125 := rfl
  have hBridge23 : ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH1) = N3.frac (3381033005169165099455846771745509778634922620426414379059091057189749638966356161675738713431648377523832935930410868869487) (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 + (3381033005169165099455846771745509778634922620426414379059091057189749638966356161675738713431648377523832935930410868869487 : Int) * 1) * (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 : Int) = (471157297140803047000775283206781837899419638701606818932260262913399030386833309928822785247017130122411384627213754198947612 : Int) * 1 * 467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH1)) = N3.frac (471157297140803047000775283206781837899419638701606818932260262913399030386833309928822785247017130122411384627213754198947612) (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (471157297140803047000775283206781837899419638701606818932260262913399030386833309928822785247017130122411384627213754198947612 : Int) * 467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 = (471157297140803047000775283206781837899419638701606818932260262913399030386833309928822785247017130122411384627213754198947612 : Int) * 467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082F04LogY ^ 2) * q11EdgeS001G004082F04LogH1)) = q11EdgeS001G004082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 0 5 q11EdgeS001G004082F04LogH1 q11EdgeS001G004082F04LogH0 q11EdgeS001G004082F04LogH1_exact hBridge32
theorem q11EdgeS001G004082F04LogP0_exact : (q11EdgeS001G004082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082F04LogP0 := by
  have hBridge1 : q11EdgeS001G004082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082F04LogP1_exact : (q11EdgeS001G004082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082F04LogP1 := by
  have hBridge1 : q11EdgeS001G004082F04LogP1 = N3.frac (78770910064331389589689) (3680111603144875334359225) := rfl
  have hBridge2 : q11EdgeS001G004082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt4 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge8 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge10 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78770910064331389589689 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1 * 3680111603144875334359225 := rfl
  have hBridge15 : (q11EdgeS001G004082F04LogP0 * (q11EdgeS001G004082F04LogY ^ 2)) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78770910064331389589689 : Int) * 3680111603144875334359225 = (78770910064331389589689 : Int) * 3680111603144875334359225 := rfl
  have hBridge19 : (q11EdgeS001G004082F04LogP0 * (q11EdgeS001G004082F04LogY ^ 2)) = q11EdgeS001G004082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 0 q11EdgeS001G004082F04LogP0 q11EdgeS001G004082F04LogP1 q11EdgeS001G004082F04LogP0_exact hBridge19
theorem q11EdgeS001G004082F04LogP2_exact : (q11EdgeS001G004082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082F04LogP2 := by
  have hBridge1 : q11EdgeS001G004082F04LogP2 = N3.frac (6204856272362984203227185980520346243775116721) (13543221411601544406948765847681047239841342600625) := rfl
  have hBridge2 : q11EdgeS001G004082F04LogP1 = N3.frac (78770910064331389589689) (3680111603144875334359225) := rfl
  have hBridge3 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt4 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge8 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge10 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge9.trans hBridge8
  have hInt11 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13543221411601544406948765847681047239841342600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78770910064331389589689 : Int) * (78770910064331389589689 : Int) * (13543221411601544406948765847681047239841342600625 : Int) = (6204856272362984203227185980520346243775116721 : Int) * 3680111603144875334359225 * 3680111603144875334359225 := rfl
  have hBridge15 : (q11EdgeS001G004082F04LogP1 * (q11EdgeS001G004082F04LogY ^ 2)) = N3.frac (6204856272362984203227185980520346243775116721) (13543221411601544406948765847681047239841342600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13543221411601544406948765847681047239841342600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13543221411601544406948765847681047239841342600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6204856272362984203227185980520346243775116721 : Int) * 13543221411601544406948765847681047239841342600625 = (6204856272362984203227185980520346243775116721 : Int) * 13543221411601544406948765847681047239841342600625 := rfl
  have hBridge19 : (q11EdgeS001G004082F04LogP1 * (q11EdgeS001G004082F04LogY ^ 2)) = q11EdgeS001G004082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 1 q11EdgeS001G004082F04LogP1 q11EdgeS001G004082F04LogP2 q11EdgeS001G004082F04LogP1_exact hBridge19
theorem q11EdgeS001G004082F04LogP3_exact : (q11EdgeS001G004082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082F04LogP3 := by
  have hBridge1 : q11EdgeS001G004082F04LogP3 = N3.frac (488762175392407142209238952796948895642284669759434428444560273089769) (49840566260794961115038695955036251753188004039633274362880981779459515625) := rfl
  have hBridge2 : q11EdgeS001G004082F04LogP2 = N3.frac (6204856272362984203227185980520346243775116721) (13543221411601544406948765847681047239841342600625) := rfl
  have hBridge3 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt4 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge8 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge10 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge9.trans hBridge8
  have hInt11 : (13543221411601544406948765847681047239841342600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49840566260794961115038695955036251753188004039633274362880981779459515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6204856272362984203227185980520346243775116721 : Int) * (78770910064331389589689 : Int) * (49840566260794961115038695955036251753188004039633274362880981779459515625 : Int) = (488762175392407142209238952796948895642284669759434428444560273089769 : Int) * 13543221411601544406948765847681047239841342600625 * 3680111603144875334359225 := rfl
  have hBridge15 : (q11EdgeS001G004082F04LogP2 * (q11EdgeS001G004082F04LogY ^ 2)) = N3.frac (488762175392407142209238952796948895642284669759434428444560273089769) (49840566260794961115038695955036251753188004039633274362880981779459515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49840566260794961115038695955036251753188004039633274362880981779459515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49840566260794961115038695955036251753188004039633274362880981779459515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (488762175392407142209238952796948895642284669759434428444560273089769 : Int) * 49840566260794961115038695955036251753188004039633274362880981779459515625 = (488762175392407142209238952796948895642284669759434428444560273089769 : Int) * 49840566260794961115038695955036251753188004039633274362880981779459515625 := rfl
  have hBridge19 : (q11EdgeS001G004082F04LogP2 * (q11EdgeS001G004082F04LogY ^ 2)) = q11EdgeS001G004082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 2 q11EdgeS001G004082F04LogP2 q11EdgeS001G004082F04LogP3 q11EdgeS001G004082F04LogP2_exact hBridge19
theorem q11EdgeS001G004082F04LogP4_exact : (q11EdgeS001G004082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082F04LogP4 := by
  have hBridge1 : q11EdgeS001G004082F04LogP4 = N3.frac (38500241360682267604194012676076755481794864170564348275341814523160416356918464337173791841) (183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625) := rfl
  have hBridge2 : q11EdgeS001G004082F04LogP3 = N3.frac (488762175392407142209238952796948895642284669759434428444560273089769) (49840566260794961115038695955036251753188004039633274362880981779459515625) := rfl
  have hBridge3 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt4 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge8 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge10 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge9.trans hBridge8
  have hInt11 : (49840566260794961115038695955036251753188004039633274362880981779459515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (488762175392407142209238952796948895642284669759434428444560273089769 : Int) * (78770910064331389589689 : Int) * (183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625 : Int) = (38500241360682267604194012676076755481794864170564348275341814523160416356918464337173791841 : Int) * 49840566260794961115038695955036251753188004039633274362880981779459515625 * 3680111603144875334359225 := rfl
  have hBridge15 : (q11EdgeS001G004082F04LogP3 * (q11EdgeS001G004082F04LogY ^ 2)) = N3.frac (38500241360682267604194012676076755481794864170564348275341814523160416356918464337173791841) (183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38500241360682267604194012676076755481794864170564348275341814523160416356918464337173791841 : Int) * 183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625 = (38500241360682267604194012676076755481794864170564348275341814523160416356918464337173791841 : Int) * 183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625 := rfl
  have hBridge19 : (q11EdgeS001G004082F04LogP3 * (q11EdgeS001G004082F04LogY ^ 2)) = q11EdgeS001G004082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 3 q11EdgeS001G004082F04LogP3 q11EdgeS001G004082F04LogP4 q11EdgeS001G004082F04LogP3_exact hBridge19
theorem q11EdgeS001G004082F04LogP5_exact : (q11EdgeS001G004082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082F04LogP5 := by
  have hBridge1 : q11EdgeS001G004082F04LogP5 = N3.frac (3032699049677354466316991285432970021333657775742002615668474387348975420606673750048553743118391990052073285927449) (675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625) := rfl
  have hBridge2 : q11EdgeS001G004082F04LogP4 = N3.frac (38500241360682267604194012676076755481794864170564348275341814523160416356918464337173791841) (183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625) := rfl
  have hBridge3 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt4 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge8 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge10 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge9.trans hBridge8
  have hInt11 : (183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38500241360682267604194012676076755481794864170564348275341814523160416356918464337173791841 : Int) * (78770910064331389589689 : Int) * (675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625 : Int) = (3032699049677354466316991285432970021333657775742002615668474387348975420606673750048553743118391990052073285927449 : Int) * 183418846203662529105073501290210389768496367415964380033794914166593832940875329220376438250390625 * 3680111603144875334359225 := rfl
  have hBridge15 : (q11EdgeS001G004082F04LogP4 * (q11EdgeS001G004082F04LogY ^ 2)) = N3.frac (3032699049677354466316991285432970021333657775742002615668474387348975420606673750048553743118391990052073285927449) (675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3032699049677354466316991285432970021333657775742002615668474387348975420606673750048553743118391990052073285927449 : Int) * 675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625 = (3032699049677354466316991285432970021333657775742002615668474387348975420606673750048553743118391990052073285927449 : Int) * 675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625 := rfl
  have hBridge19 : (q11EdgeS001G004082F04LogP4 * (q11EdgeS001G004082F04LogY ^ 2)) = q11EdgeS001G004082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 4 q11EdgeS001G004082F04LogP4 q11EdgeS001G004082F04LogP5 q11EdgeS001G004082F04LogP4_exact hBridge19
theorem q11EdgeS001G004082F04LogP6_exact : (q11EdgeS001G004082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082F04LogP6 := by
  have hBridge1 : q11EdgeS001G004082F04LogP6 = N3.frac (238888464094318161777427236584340034163970338607209967332942839830283182728831052900353634341933091521449716511460862743913991301932473361) (2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625) := rfl
  have hBridge2 : q11EdgeS001G004082F04LogP5 = N3.frac (3032699049677354466316991285432970021333657775742002615668474387348975420606673750048553743118391990052073285927449) (675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625) := rfl
  have hBridge3 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hInt4 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge8 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge10 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge9.trans hBridge8
  have hInt11 : (675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3032699049677354466316991285432970021333657775742002615668474387348975420606673750048553743118391990052073285927449 : Int) * (78770910064331389589689 : Int) * (2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625 : Int) = (238888464094318161777427236584340034163970338607209967332942839830283182728831052900353634341933091521449716511460862743913991301932473361 : Int) * 675001824149543841127445074220831642309934655239798563568832859821369813488985503271496459644423494581367318457840322265625 * 3680111603144875334359225 := rfl
  have hBridge15 : (q11EdgeS001G004082F04LogP5 * (q11EdgeS001G004082F04LogY ^ 2)) = N3.frac (238888464094318161777427236584340034163970338607209967332942839830283182728831052900353634341933091521449716511460862743913991301932473361) (2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238888464094318161777427236584340034163970338607209967332942839830283182728831052900353634341933091521449716511460862743913991301932473361 : Int) * 2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625 = (238888464094318161777427236584340034163970338607209967332942839830283182728831052900353634341933091521449716511460862743913991301932473361 : Int) * 2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625 := rfl
  have hBridge19 : (q11EdgeS001G004082F04LogP5 * (q11EdgeS001G004082F04LogY ^ 2)) = q11EdgeS001G004082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04LogY ^ 2) 5 q11EdgeS001G004082F04LogP5 q11EdgeS001G004082F04LogP6 q11EdgeS001G004082F04LogP5_exact hBridge19
def q11EdgeS001G004082F04LogPositive : QI := ⟨((4248691820435 : Rat) / 1099511627776), ((4248691820501 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082F04LogPositive_exact : logPos q11EdgeS001G004082F04LogArgument q11EdgeS001G004082F04LogK = q11EdgeS001G004082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082F04LogArgument q11EdgeS001G004082F04LogK q11EdgeS001G004082F04LogDown q11EdgeS001G004082F04LogUp q11EdgeS001G004082F04LogY q11EdgeS001G004082F04LogH0 q11EdgeS001G004082F04LogP6 q11EdgeS001G004082F04LogPositive
    q11EdgeS001G004082F04LogDown_exact q11EdgeS001G004082F04LogUp_exact q11EdgeS001G004082F04LogY_exact q11EdgeS001G004082F04LogH0_exact q11EdgeS001G004082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F04LogDown = N3.frac (818850069909) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082F04LogUp = N3.frac (409425034955) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082F04LogY = N3.frac (-280661557867) (1918361697685) := rfl
  have hBridge7 : q11EdgeS001G004082F04LogH0 = N3.frac (471157297140803047000775283206781837899419638701606818932260262913399030386833309928822785247017130122411384627213754198947612) (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125) := rfl
  have hBridge8 : q11EdgeS001G004082F04LogP6 = N3.frac (238888464094318161777427236584340034163970338607209967332942839830283182728831052900353634341933091521449716511460862743913991301932473361) (2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818850069909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818850069908 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918361697685 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918361697684 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280661557867 : Int) * 1 < (0 : Int) * 1918361697685 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280661557866 rfl
  have hBridge16 : q11EdgeS001G004082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082F04LogY) = N3.frac (280661557867) (1918361697685) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280661557867) (1918361697685))
  have hInt18 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280661557867 : Int) * (471157297140803047000775283206781837899419638701606818932260262913399030386833309928822785247017130122411384627213754198947612 : Int) * (897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625 : Int) = (-132235741015942808022658012941603514124452578653167254957638354932773575976575908409471441792793812154991431620130347297086249435839463604 : Int) * 1918361697685 * 467776264135633881901319436435036328120784716081180404553201171856209280747866953767147046533585481744887551691283343330078125 := rfl
  have hBridge22 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0) = N3.frac (-132235741015942808022658012941603514124452578653167254957638354932773575976575908409471441792793812154991431620130347297086249435839463604) (897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-132235741015942808022658012941603514124452578653167254957638354932773575976575908409471441792793812154991431620130347297086249435839463604 : Int) * (897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625 : Int) = (-264471482031885616045316025883207028248905157306334509915276709865547151953151816818942883585587624309982863240260694594172498871678927208 : Int) * 1 * 897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0)) = N3.frac (-264471482031885616045316025883207028248905157306334509915276709865547151953151816818942883585587624309982863240260694594172498871678927208) (897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4765367849412354905973868535428443636911994036609543449273953074513040556768778323115116664542291848228578674782886972105696207477739255892305973509395751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280661557867 : Int) * (238888464094318161777427236584340034163970338607209967332942839830283182728831052900353634341933091521449716511460862743913991301932473361 : Int) * (4765367849412354905973868535428443636911994036609543449273953074513040556768778323115116664542291848228578674782886972105696207477739255892305973509395751953125 : Int) = (67046808489166228507604461934997649924515918155479044430033916496430335948444751522859139729622212830689566682412118297706761071858255541134737480987 : Int) * 1918361697685 * 2484082045196693011857051179596380139197740477644186002577221840114567089529571579424294631669061116338204186992385046570241467126792748359619140625 := rfl
  have hBridge32 : ((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) = N3.frac (67046808489166228507604461934997649924515918155479044430033916496430335948444751522859139729622212830689566682412118297706761071858255541134737480987) (4765367849412354905973868535428443636911994036609543449273953074513040556768778323115116664542291848228578674782886972105696207477739255892305973509395751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918361697685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280661557867 : Int) * (-280661557867 : Int) * (3680111603144875334359225 : Int) = (78770910064331389589689 : Int) * 1918361697685 * 1918361697685 := rfl
  have hBridge37 : (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) = N3.frac (78770910064331389589689) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082F04LogY ^ 2) = (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogY) := pow_two q11EdgeS001G004082F04LogY
  have hBridge39 : (q11EdgeS001G004082F04LogY ^ 2) = N3.frac (78770910064331389589689) (3680111603144875334359225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3680111603144875334359225 - (78770910064331389589689 : Int) * 1) * (3680111603144875334359225 : Int) = (3601340693080543944769536 : Int) * 1 * 3680111603144875334359225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2)) = N3.frac (3601340693080543944769536) (3680111603144875334359225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4765367849412354905973868535428443636911994036609543449273953074513040556768778323115116664542291848228578674782886972105696207477739255892305973509395751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3680111603144875334359225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4663367583450654511799893408289759105786772122674142363605659164776689995064271417433166227544256361109712961789555887297504450986602922311786535321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3601340693080543944769536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (67046808489166228507604461934997649924515918155479044430033916496430335948444751522859139729622212830689566682412118297706761071858255541134737480987 : Int) * 3680111603144875334359225 * (4663367583450654511799893408289759105786772122674142363605659164776689995064271417433166227544256361109712961789555887297504450986602922311786535321600000000000 : Int) = (67046808489166228507604461934997649924515918155479044430033916496430335948444751522859139729622212830689566682412118297706761071858255541134737480987 : Int) * 4765367849412354905973868535428443636911994036609543449273953074513040556768778323115116664542291848228578674782886972105696207477739255892305973509395751953125 * (3601340693080543944769536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2))) = N3.frac (67046808489166228507604461934997649924515918155479044430033916496430335948444751522859139729622212830689566682412118297706761071858255541134737480987) (4663367583450654511799893408289759105786772122674142363605659164776689995064271417433166227544256361109712961789555887297504450986602922311786535321600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4663367583450654511799893408289759105786772122674142363605659164776689995064271417433166227544256361109712961789555887297504450986602922311786535321600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2331683791725327255899946704144879552893386061337071181802829582388344997532135708716583113772128180554856480894777943648752225493301461155893267660800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (67046808489166228507604461934997649924515918155479044430033916496430335948444751522859139729622212830689566682412118297706761071858255541134737480987 : Int) * (2331683791725327255899946704144879552893386061337071181802829582388344997532135708716583113772128180554856480894777943648752225493301461155893267660800000000000 : Int) = (67046808489166228507604461934997649924515918155479044430033916496430335948444751522859139729622212830689566682412118297706761071858255541134737480987 : Int) * 1 * 4663367583450654511799893408289759105786772122674142363605659164776689995064271417433166227544256361109712961789555887297504450986602922311786535321600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2)))) = N3.frac (67046808489166228507604461934997649924515918155479044430033916496430335948444751522859139729622212830689566682412118297706761071858255541134737480987) (2331683791725327255899946704144879552893386061337071181802829582388344997532135708716583113772128180554856480894777943648752225493301461155893267660800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G004082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G004082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G004082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G004082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409425034955 : Int) * 1099511627776 - (818850069909 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G004082F04LogUp - q11EdgeS001G004082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818850069909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818850069909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818850069909 : Int) = (1 : Int) * 1099511627776 * (818850069909 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082F04LogUp - q11EdgeS001G004082F04LogDown) / q11EdgeS001G004082F04LogDown) = N3.frac (1) (818850069909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2331683791725327255899946704144879552893386061337071181802829582388344997532135708716583113772128180554856480894777943648752225493301461155893267660800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (35907930392570039740859179243831145114558145344590896199763575568780512961994889914235379952090773980544789805779580332190784272596842501800756321976320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-264471482031885616045316025883207028248905157306334509915276709865547151953151816818942883585587624309982863240260694594172498871678927208 : Int) * 2331683791725327255899946704144879552893386061337071181802829582388344997532135708716583113772128180554856480894777943648752225493301461155893267660800000000000 - (67046808489166228507604461934997649924515918155479044430033916496430335948444751522859139729622212830689566682412118297706761071858255541134737480987 : Int) * 897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625) * (35907930392570039740859179243831145114558145344590896199763575568780512961994889914235379952090773980544789805779580332190784272596842501800756321976320000000000 : Int) = (-10582799005485293839924980627109145392204192324644373761483711443541638342102997429787256546588945085247687090950838569233910282066076255344805734608336549206483 : Int) * 897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625 * 2331683791725327255899946704144879552893386061337071181802829582388344997532135708716583113772128180554856480894777943648752225493301461155893267660800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2))))) = N3.frac (-10582799005485293839924980627109145392204192324644373761483711443541638342102997429787256546588945085247687090950838569233910282066076255344805734608336549206483) (35907930392570039740859179243831145114558145344590896199763575568780512961994889914235379952090773980544789805779580332190784272596842501800756321976320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (35907930392570039740859179243831145114558145344590896199763575568780512961994889914235379952090773980544789805779580332190784272596842501800756321976320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1753316913699708971721639611515192632546784440653852353504080838319360984472406734093524411723182323268788564735331070907753138310392700283240054784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10582799005485293839924980627109145392204192324644373761483711443541638342102997429787256546588945085247687090950838569233910282066076255344805734608336549206483 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 35907930392570039740859179243831145114558145344590896199763575568780512961994889914235379952090773980544789805779580332190784272596842501800756321976320000000000) * (1753316913699708971721639611515192632546784440653852353504080838319360984472406734093524411723182323268788564735331070907753138310392700283240054784000000000000000000000 : Int) = (6775101819464397720625596663866390435372388079257402617335789440864681730170929192196004054742621092187326701665299544920017989512739148280764001790539947745166663871193 : Int) * 35907930392570039740859179243831145114558145344590896199763575568780512961994889914235379952090773980544789805779580332190784272596842501800756321976320000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2))))) + ((q11EdgeS001G004082F04LogK : Rat) * L2.lo)) = N3.frac (6775101819464397720625596663866390435372388079257402617335789440864681730170929192196004054742621092187326701665299544920017989512739148280764001790539947745166663871193) (1753316913699708971721639611515192632546784440653852353504080838319360984472406734093524411723182323268788564735331070907753138310392700283240054784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2331683791725327255899946704144879552893386061337071181802829582388344997532135708716583113772128180554856480894777943648752225493301461155893267660800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (179539651962850198704295896219155725572790726722954480998817877843902564809974449571176899760453869902723949028897901660953921362984212509003781609881600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-264471482031885616045316025883207028248905157306334509915276709865547151953151816818942883585587624309982863240260694594172498871678927208 : Int) * 2331683791725327255899946704144879552893386061337071181802829582388344997532135708716583113772128180554856480894777943648752225493301461155893267660800000000000 + (67046808489166228507604461934997649924515918155479044430033916496430335948444751522859139729622212830689566682412118297706761071858255541134737480987 : Int) * 897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625) * (179539651962850198704295896219155725572790726722954480998817877843902564809974449571176899760453869902723949028897901660953921362984212509003781609881600000000000 : Int) = (-52913995017101260692293303945374639823031323534846417411474784375482968570064715412875790998424417907876614678827999577078085192483540071657857319706933173960417 : Int) * 897364068203981592787821949721003734628437273675893961157434103943409078524130835871253614367202739130191059731913507527051393198681640625 * 2331683791725327255899946704144879552893386061337071181802829582388344997532135708716583113772128180554856480894777943648752225493301461155893267660800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2))))) = N3.frac (-52913995017101260692293303945374639823031323534846417411474784375482968570064715412875790998424417907876614678827999577078085192483540071657857319706933173960417) (179539651962850198704295896219155725572790726722954480998817877843902564809974449571176899760453869902723949028897901660953921362984212509003781609881600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (179539651962850198704295896219155725572790726722954480998817877843902564809974449571176899760453869902723949028897901660953921362984212509003781609881600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818850069909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59846550654283399568098632073051908524263575574318160332939292614634188269991483190392299920151289967574649676299300553651307120994737503001260536627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52913995017101260692293303945374639823031323534846417411474784375482968570064715412875790998424417907876614678827999577078085192483540071657857319706933173960417 : Int) * 818850069909 + (1 : Int) * 179539651962850198704295896219155725572790726722954480998817877843902564809974449571176899760453869902723949028897901660953921362984212509003781609881600000000000) * (59846550654283399568098632073051908524263575574318160332939292614634188269991483190392299920151289967574649676299300553651307120994737503001260536627200000000000 : Int) = (-17637998338960667473183793664318177771104707634184517788616150809288087383456366345290839718064109854277493303024974506250345533284416327168212360934844391320139 : Int) * 179539651962850198704295896219155725572790726722954480998817877843902564809974449571176899760453869902723949028897901660953921362984212509003781609881600000000000 * 818850069909 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2))))) + ((q11EdgeS001G004082F04LogUp - q11EdgeS001G004082F04LogDown) / q11EdgeS001G004082F04LogDown)) = N3.frac (-17637998338960667473183793664318177771104707634184517788616150809288087383456366345290839718064109854277493303024974506250345533284416327168212360934844391320139) (59846550654283399568098632073051908524263575574318160332939292614634188269991483190392299920151289967574649676299300553651307120994737503001260536627200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59846550654283399568098632073051908524263575574318160332939292614634188269991483190392299920151289967574649676299300553651307120994737503001260536627200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (584438971233236323907213203838397544182261480217950784501360279439786994824135578031174803907727441089596188245110356969251046103464233427746684928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17637998338960667473183793664318177771104707634184517788616150809288087383456366345290839718064109854277493303024974506250345533284416327168212360934844391320139 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 59846550654283399568098632073051908524263575574318160332939292614634188269991483190392299920151289967574649676299300553651307120994737503001260536627200000000000) * (584438971233236323907213203838397544182261480217950784501360279439786994824135578031174803907727441089596188245110356969251046103464233427746684928000000000000000000000 : Int) = (2258367273189123676345090685007443604889535004602673430371717734032308156300917788610019512282736466148487210920470917795067384865738959925570797206270655912210569889549 : Int) * 59846550654283399568098632073051908524263575574318160332939292614634188269991483190392299920151289967574649676299300553651307120994737503001260536627200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2))))) + ((q11EdgeS001G004082F04LogUp - q11EdgeS001G004082F04LogDown) / q11EdgeS001G004082F04LogDown)) + ((q11EdgeS001G004082F04LogK : Rat) * L2.hi)) = N3.frac (2258367273189123676345090685007443604889535004602673430371717734032308156300917788610019512282736466148487210920470917795067384865738959925570797206270655912210569889549) (584438971233236323907213203838397544182261480217950784501360279439786994824135578031174803907727441089596188245110356969251046103464233427746684928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1753316913699708971721639611515192632546784440653852353504080838319360984472406734093524411723182323268788564735331070907753138310392700283240054784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248691820435 : Int) * 1753316913699708971721639611515192632546784440653852353504080838319360984472406734093524411723182323268788564735331070907753138310392700283240054784000000000000000000000 ≤ (6775101819464397720625596663866390435372388079257402617335789440864681730170929192196004054742621092187326701665299544920017989512739148280764001790539947745166663871193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1146916290798939807480094738954130281535675579714316346632375064422831724295961883475569455396591143458020952161262212788016168528130997278265832202179429426865025056768 rfl
  have hInt115 : (6775101819464397720625596663866390435372388079257402617335789440864681730170929192196004054742621092187326701665299544920017989512739148280764001790539947745166663871193 : Int) * 1099511627776 < ((4248691820435 : Int)+1) * 1753316913699708971721639611515192632546784440653852353504080838319360984472406734093524411723182323268788564735331070907753138310392700283240054784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606400622900769164241544872561062351011108860939536006871705773896529260176444850617954956326591179810767612574068858119736969782261703004974222581820570573134974943231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2))))) + ((q11EdgeS001G004082F04LogK : Rat) * L2.lo))) = N3.frac (4248691820435) 1099511627776 := root129_rdn_cert (4248691820435 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (584438971233236323907213203838397544182261480217950784501360279439786994824135578031174803907727441089596188245110356969251046103464233427746684928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248691820501 : Int)-1) * 584438971233236323907213203838397544182261480217950784501360279439786994824135578031174803907727441089596188245110356969251046103464233427746684928000000000000000000000 < (2258367273189123676345090685007443604889535004602673430371717734032308156300917788610019512282736466148487210920470917795067384865738959925570797206270655912210569889549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133888949106705281070346894152313384187060166865572119652045937282882273264943044660181737794161954106599330231135526479225762095561042612410692457841853730633520513023 rfl
  have hInt119 : (2258367273189123676345090685007443604889535004602673430371717734032308156300917788610019512282736466148487210920470917795067384865738959925570797206270655912210569889549 : Int) * 1099511627776 ≤ (4248691820501 : Int) * 584438971233236323907213203838397544182261480217950784501360279439786994824135578031174803907727441089596188245110356969251046103464233427746684928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 450550022126531042836866309686084159995201313352378664849314342156904721559192533370993066113565486982996858013974830490025284007903190815335992470158146269366479486976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2))))) + ((q11EdgeS001G004082F04LogUp - q11EdgeS001G004082F04LogDown) / q11EdgeS001G004082F04LogDown)) + ((q11EdgeS001G004082F04LogK : Rat) * L2.hi))) = N3.frac (4248691820501) 1099511627776 := root129_rup_cert (4248691820501 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082F04LogPositive.lo = N3.frac (4248691820435) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G004082F04LogPositive.hi = N3.frac (4248691820501) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248691820435 : Int) * 1099511627776 = (4248691820435 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2))))) + ((q11EdgeS001G004082F04LogK : Rat) * L2.lo))) = q11EdgeS001G004082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248691820501 : Int) * 1099511627776 = (4248691820501 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082F04LogY * q11EdgeS001G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F04LogY) * q11EdgeS001G004082F04LogP6) / ((1 : Rat) - (q11EdgeS001G004082F04LogY ^ 2))))) + ((q11EdgeS001G004082F04LogUp - q11EdgeS001G004082F04LogDown) / q11EdgeS001G004082F04LogDown)) + ((q11EdgeS001G004082F04LogK : Rat) * L2.hi))) = q11EdgeS001G004082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082F04LogValue : QI := ⟨((4248691820435 : Rat) / 1099511627776), ((4248691820501 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082F04LogValue_exact : logI q11EdgeS001G004082F04LogArgument = q11EdgeS001G004082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082F04LogArgument q11EdgeS001G004082F04LogK q11EdgeS001G004082F04LogPositive q11EdgeS001G004082F04LogValue q11EdgeS001G004082F04LogK_exact q11EdgeS001G004082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F04LogArgument = N3.frac (4665483127596065449793548511050850779885321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (4665483127596065449793548511050850779885321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4665483127596065449793548511050850779885320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082F04LogPositive.lo = N3.frac (4248691820435) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G004082F04LogPositive.hi = N3.frac (4248691820501) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G004082F04LogValue.lo = N3.frac (4248691820435) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G004082F04LogValue.hi = N3.frac (4248691820501) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248691820435 : Int) * 1099511627776 = (4248691820435 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G004082F04LogPositive.lo = q11EdgeS001G004082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248691820501 : Int) * 1099511627776 = (4248691820501 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G004082F04LogPositive.hi = q11EdgeS001G004082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082F04AtanMagnitude : Rat := ((2159834734642664852861 : Rat) / 24434537587500000000)
def q11EdgeS001G004082F04AtanReduced : Rat := ((24434537587500000000 : Rat) / 2159834734642664852861)
def q11EdgeS001G004082F04AtanRatio : Rat := ((24434537587500000000 : Rat) / 2159834734642664852861)
def q11EdgeS001G004082F04AtanDown : Rat := ((6219470815 : Rat) / 549755813888)
def q11EdgeS001G004082F04AtanUp : Rat := ((12438941631 : Rat) / 1099511627776)
def q11EdgeS001G004082F04AtanIndex : Nat := 0
theorem q11EdgeS001G004082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082F04AtanArgument = q11EdgeS001G004082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082F04AtanArgument = N3.frac (2159834734642664852861) (24434537587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (0 : Int) * 24434537587500000000 ≤ (2159834734642664852861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159834734642664852861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082F04AtanMagnitude = N3.frac (2159834734642664852861) (24434537587500000000) := rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2159834734642664852861 : Int) * 24434537587500000000 = (2159834734642664852861 : Int) * 24434537587500000000 := rfl
  have hBridge11 : q11EdgeS001G004082F04AtanArgument = q11EdgeS001G004082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082F04AtanMagnitude = q11EdgeS001G004082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G004082F04AtanMagnitude = N3.frac (2159834734642664852861) (24434537587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (1 : Int) * 24434537587500000000 < (2159834734642664852861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2135400197055164852860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24434537587500000000 * (2159834734642664852861 : Int) = (24434537587500000000 : Int) * 1 * (2159834734642664852861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082F04AtanMagnitude) = N3.frac (24434537587500000000) (2159834734642664852861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082F04AtanReduced = N3.frac (24434537587500000000) (2159834734642664852861) := rfl
  have hInt14 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24434537587500000000 : Int) * 2159834734642664852861 = (24434537587500000000 : Int) * 2159834734642664852861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082F04AtanMagnitude) = q11EdgeS001G004082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082F04AtanIndex_exact : atIdx q11EdgeS001G004082F04AtanReduced = q11EdgeS001G004082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G004082F04AtanReduced = N3.frac (24434537587500000000) (2159834734642664852861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2159834734642664852861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2159834734642664852860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24434537587500000000 : Int) * 8 < (1 : Int) * 2159834734642664852861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1964358433942664852860 rfl
  have hBridge13 : q11EdgeS001G004082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082F04AtanIndex]
theorem q11EdgeS001G004082F04AtanRatio_exact : (q11EdgeS001G004082F04AtanReduced - (q11EdgeS001G004082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082F04AtanReduced * ((q11EdgeS001G004082F04AtanIndex : Rat) / 4)) = q11EdgeS001G004082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G004082F04AtanReduced = N3.frac (24434537587500000000) (2159834734642664852861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24434537587500000000 : Int) * 1 - (0 : Int) * 2159834734642664852861) * (2159834734642664852861 : Int) = (24434537587500000000 : Int) * 2159834734642664852861 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082F04AtanReduced - ((q11EdgeS001G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (24434537587500000000) (2159834734642664852861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24434537587500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2159834734642664852861 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082F04AtanReduced * ((q11EdgeS001G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082F04AtanReduced * ((q11EdgeS001G004082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24434537587500000000 : Int) * 1 * (2159834734642664852861 : Int) = (24434537587500000000 : Int) * 2159834734642664852861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082F04AtanReduced - ((q11EdgeS001G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082F04AtanReduced * ((q11EdgeS001G004082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24434537587500000000) (2159834734642664852861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082F04AtanRatio = N3.frac (24434537587500000000) (2159834734642664852861) := rfl
  have hInt35 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2159834734642664852861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24434537587500000000 : Int) * 2159834734642664852861 = (24434537587500000000 : Int) * 2159834734642664852861 := rfl
  have hBridge38 : ((q11EdgeS001G004082F04AtanReduced - ((q11EdgeS001G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082F04AtanReduced * ((q11EdgeS001G004082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082F04AtanDown_exact : rdn q11EdgeS001G004082F04AtanRatio = q11EdgeS001G004082F04AtanDown := by
  have hBridge1 : q11EdgeS001G004082F04AtanRatio = N3.frac (24434537587500000000) (2159834734642664852861) := rfl
  have hInt2 : 0 < (2159834734642664852861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12438941630 : Int) * 2159834734642664852861 ≤ (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2119334018009482496570 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 < ((12438941630 : Int)+1) * 2159834734642664852861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40500716633182356290 rfl
  have hBridge5 : (rdn q11EdgeS001G004082F04AtanRatio) = N3.frac (12438941630) 1099511627776 := root129_rdn_cert (12438941630 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12438941630 : Int) * 549755813888 = (6219470815 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082F04AtanRatio) = q11EdgeS001G004082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082F04AtanUp_exact : rup q11EdgeS001G004082F04AtanRatio = q11EdgeS001G004082F04AtanUp := by
  have hBridge1 : q11EdgeS001G004082F04AtanRatio = N3.frac (24434537587500000000) (2159834734642664852861) := rfl
  have hInt2 : 0 < (2159834734642664852861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12438941631 : Int)-1) * 2159834734642664852861 < (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2119334018009482496569 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 ≤ (12438941631 : Int) * 2159834734642664852861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40500716633182356291 rfl
  have hBridge5 : (rup q11EdgeS001G004082F04AtanRatio) = N3.frac (12438941631) 1099511627776 := root129_rup_cert (12438941631 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082F04AtanUp = N3.frac (12438941631) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12438941631 : Int) * 1099511627776 = (12438941631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082F04AtanRatio) = q11EdgeS001G004082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082F04AtanH0 : Rat := ((1747483229423467824712667693010394108842521884087033297703388611528789867279026856507578227165397871825697044225929344257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G004082F04AtanH1 : Rat := ((1927246556146790090873563193439467441900392805897738609749057817940679721959264800334054577966911 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G004082F04AtanH2 : Rat := ((19129892041022368262216317995724786134732505287519994787834408162776149637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G004082F04AtanH3 : Rat := ((9042141278884774199836076825288753366836748642239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G004082F04AtanH4 : Rat := ((3324197867585262499563959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G004082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082F04AtanP1 : Rat := ((38681817218636764225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G004082F04AtanP2 : Rat := ((1496282983336023654249228320778239850625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G004082F04AtanP3 : Rat := ((57878944868760586342857729938672623242168280356597343890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G004082F04AtanP4 : Rat := ((2238862766220951240590103850739296148483790141218794589162296665100822312890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G004082F04AtanP5 : Rat := ((86603280300570328204810779809412553806806881667530585598599189628523091483904171142711756337890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G004082F04AtanP6 : Rat := ((3349972259121027407435811084961073259786480113418035341279208791055939718142108081413518691033994419848667011962890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G004082F04AtanH6_exact : hsum (-q11EdgeS001G004082F04AtanDown ^ 2) 6 0 = q11EdgeS001G004082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge8 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (-38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082F04AtanH5_exact : hsum (-q11EdgeS001G004082F04AtanDown ^ 2) 5 1 = q11EdgeS001G004082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge8 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (-38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38681817218636764225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH6)) = q11EdgeS001G004082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F04AtanDown ^ 2) 5 0 q11EdgeS001G004082F04AtanH6 q11EdgeS001G004082F04AtanH5 q11EdgeS001G004082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7fb80ce60e8a9a6a : q11EdgeS001G004082F04AtanH4 = N3.frac (3324197867585262499563959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanH4_exact : hsum (-q11EdgeS001G004082F04AtanDown ^ 2) 4 2 = q11EdgeS001G004082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge8 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (-38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F04AtanH4 = N3.frac (3324197867585262499563959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7fb80ce60e8a9a6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38681817218636764225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-38681817218636764225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH5) = N3.frac (-38681817218636764225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-38681817218636764225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324197867585262499563959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH5)) = N3.frac (3324197867585262499563959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324197867585262499563959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324197867585262499563959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH5)) = q11EdgeS001G004082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F04AtanDown ^ 2) 4 1 q11EdgeS001G004082F04AtanH5 q11EdgeS001G004082F04AtanH4 q11EdgeS001G004082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1e2ebf81074a5104 : q11EdgeS001G004082F04AtanH3 = N3.frac (9042141278884774199836076825288753366836748642239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanH3_exact : hsum (-q11EdgeS001G004082F04AtanDown ^ 2) 3 3 = q11EdgeS001G004082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge8 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (-38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F04AtanH3 = N3.frac (9042141278884774199836076825288753366836748642239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1e2ebf81074a5104
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F04AtanH4 = N3.frac (3324197867585262499563959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7fb80ce60e8a9a6a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-38681817218636764225 : Int) * (3324197867585262499563959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-128586014312515221317582449035402469190566775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH4) = N3.frac (-128586014312515221317582449035402469190566775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-128586014312515221317582449035402469190566775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042141278884774199836076825288753366836748642239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH4)) = N3.frac (9042141278884774199836076825288753366836748642239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042141278884774199836076825288753366836748642239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042141278884774199836076825288753366836748642239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH4)) = q11EdgeS001G004082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F04AtanDown ^ 2) 3 2 q11EdgeS001G004082F04AtanH4 q11EdgeS001G004082F04AtanH3 q11EdgeS001G004082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c087d25b8b0d0e54 : q11EdgeS001G004082F04AtanH2 = N3.frac (19129892041022368262216317995724786134732505287519994787834408162776149637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanH2_exact : hsum (-q11EdgeS001G004082F04AtanDown ^ 2) 2 4 = q11EdgeS001G004082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge8 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (-38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F04AtanH2 = N3.frac (19129892041022368262216317995724786134732505287519994787834408162776149637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c087d25b8b0d0e54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F04AtanH3 = N3.frac (9042141278884774199836076825288753366836748642239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1e2ebf81074a5104
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-38681817218636764225 : Int) * (9042141278884774199836076825288753366836748642239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-349766456214911310565050901425683892393756667263348615221797119099775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH3) = N3.frac (-349766456214911310565050901425683892393756667263348615221797119099775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-349766456214911310565050901425683892393756667263348615221797119099775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129892041022368262216317995724786134732505287519994787834408162776149637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH3)) = N3.frac (19129892041022368262216317995724786134732505287519994787834408162776149637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129892041022368262216317995724786134732505287519994787834408162776149637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129892041022368262216317995724786134732505287519994787834408162776149637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH3)) = q11EdgeS001G004082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F04AtanDown ^ 2) 2 3 q11EdgeS001G004082F04AtanH3 q11EdgeS001G004082F04AtanH2 q11EdgeS001G004082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2d320c6f483978f0 : q11EdgeS001G004082F04AtanH1 = N3.frac (1927246556146790090873563193439467441900392805897738609749057817940679721959264800334054577966911) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanH1_exact : hsum (-q11EdgeS001G004082F04AtanDown ^ 2) 1 5 = q11EdgeS001G004082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge8 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (-38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F04AtanH1 = N3.frac (1927246556146790090873563193439467441900392805897738609749057817940679721959264800334054577966911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2d320c6f483978f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F04AtanH2 = N3.frac (19129892041022368262216317995724786134732505287519994787834408162776149637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c087d25b8b0d0e54
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-38681817218636764225 : Int) * (19129892041022368262216317995724786134732505287519994787834408162776149637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-147995797468616287569674236964349010641352947522288132843007867651358725610070975727617667265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH2) = N3.frac (-147995797468616287569674236964349010641352947522288132843007867651358725610070975727617667265) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-147995797468616287569674236964349010641352947522288132843007867651358725610070975727617667265 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927246556146790090873563193439467441900392805897738609749057817940679721959264800334054577966911 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH2)) = N3.frac (1927246556146790090873563193439467441900392805897738609749057817940679721959264800334054577966911) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927246556146790090873563193439467441900392805897738609749057817940679721959264800334054577966911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927246556146790090873563193439467441900392805897738609749057817940679721959264800334054577966911 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH2)) = q11EdgeS001G004082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F04AtanDown ^ 2) 1 4 q11EdgeS001G004082F04AtanH2 q11EdgeS001G004082F04AtanH1 q11EdgeS001G004082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ca015f4a4fe2716b : q11EdgeS001G004082F04AtanH0 = N3.frac (1747483229423467824712667693010394108842521884087033297703388611528789867279026856507578227165397871825697044225929344257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanH0_exact : hsum (-q11EdgeS001G004082F04AtanDown ^ 2) 0 6 = q11EdgeS001G004082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge8 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (-38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F04AtanH0 = N3.frac (1747483229423467824712667693010394108842521884087033297703388611528789867279026856507578227165397871825697044225929344257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ca015f4a4fe2716b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F04AtanH1 = N3.frac (1927246556146790090873563193439467441900392805897738609749057817940679721959264800334054577966911) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2d320c6f483978f0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-38681817218636764225 : Int) * (1927246556146790090873563193439467441900392805897738609749057817940679721959264800334054577966911 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-74549399020117310332293511175450640374712036650192913454097536316384730417428529867309771257906675358520400158558975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH1) = N3.frac (-74549399020117310332293511175450640374712036650192913454097536316384730417428529867309771257906675358520400158558975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-74549399020117310332293511175450640374712036650192913454097536316384730417428529867309771257906675358520400158558975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747483229423467824712667693010394108842521884087033297703388611528789867279026856507578227165397871825697044225929344257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH1)) = N3.frac (1747483229423467824712667693010394108842521884087033297703388611528789867279026856507578227165397871825697044225929344257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747483229423467824712667693010394108842521884087033297703388611528789867279026856507578227165397871825697044225929344257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747483229423467824712667693010394108842521884087033297703388611528789867279026856507578227165397871825697044225929344257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082F04AtanDown ^ 2)) * q11EdgeS001G004082F04AtanH1)) = q11EdgeS001G004082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F04AtanDown ^ 2) 0 5 q11EdgeS001G004082F04AtanH1 q11EdgeS001G004082F04AtanH0 q11EdgeS001G004082F04AtanH1_exact hBridge33
theorem q11EdgeS001G004082F04AtanP0_exact : (q11EdgeS001G004082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G004082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_371872ae9ef86c21 : q11EdgeS001G004082F04AtanP1 = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanP1_exact : (q11EdgeS001G004082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G004082F04AtanP1 = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_371872ae9ef86c21
  have hBridge2 : q11EdgeS001G004082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge10 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38681817218636764225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F04AtanP0 * (q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38681817218636764225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (38681817218636764225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F04AtanP0 * (q11EdgeS001G004082F04AtanDown ^ 2)) = q11EdgeS001G004082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04AtanDown ^ 2) 0 q11EdgeS001G004082F04AtanP0 q11EdgeS001G004082F04AtanP1 q11EdgeS001G004082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ac66f65226bbcc0 : q11EdgeS001G004082F04AtanP2 = N3.frac (1496282983336023654249228320778239850625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanP2_exact : (q11EdgeS001G004082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G004082F04AtanP2 = N3.frac (1496282983336023654249228320778239850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ac66f65226bbcc0
  have hBridge2 : q11EdgeS001G004082F04AtanP1 = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_371872ae9ef86c21
  have hBridge3 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge10 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38681817218636764225 : Int) * (38681817218636764225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1496282983336023654249228320778239850625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F04AtanP1 * (q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (1496282983336023654249228320778239850625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1496282983336023654249228320778239850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1496282983336023654249228320778239850625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F04AtanP1 * (q11EdgeS001G004082F04AtanDown ^ 2)) = q11EdgeS001G004082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04AtanDown ^ 2) 1 q11EdgeS001G004082F04AtanP1 q11EdgeS001G004082F04AtanP2 q11EdgeS001G004082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f642bc674a2bcb2 : q11EdgeS001G004082F04AtanP3 = N3.frac (57878944868760586342857729938672623242168280356597343890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanP3_exact : (q11EdgeS001G004082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G004082F04AtanP3 = N3.frac (57878944868760586342857729938672623242168280356597343890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6f642bc674a2bcb2
  have hBridge2 : q11EdgeS001G004082F04AtanP2 = N3.frac (1496282983336023654249228320778239850625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ac66f65226bbcc0
  have hBridge3 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge10 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1496282983336023654249228320778239850625 : Int) * (38681817218636764225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (57878944868760586342857729938672623242168280356597343890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F04AtanP2 * (q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (57878944868760586342857729938672623242168280356597343890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57878944868760586342857729938672623242168280356597343890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (57878944868760586342857729938672623242168280356597343890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F04AtanP2 * (q11EdgeS001G004082F04AtanDown ^ 2)) = q11EdgeS001G004082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04AtanDown ^ 2) 2 q11EdgeS001G004082F04AtanP2 q11EdgeS001G004082F04AtanP3 q11EdgeS001G004082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b4badeb4f4240e7c : q11EdgeS001G004082F04AtanP4 = N3.frac (2238862766220951240590103850739296148483790141218794589162296665100822312890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanP4_exact : (q11EdgeS001G004082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G004082F04AtanP4 = N3.frac (2238862766220951240590103850739296148483790141218794589162296665100822312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b4badeb4f4240e7c
  have hBridge2 : q11EdgeS001G004082F04AtanP3 = N3.frac (57878944868760586342857729938672623242168280356597343890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6f642bc674a2bcb2
  have hBridge3 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge10 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57878944868760586342857729938672623242168280356597343890625 : Int) * (38681817218636764225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2238862766220951240590103850739296148483790141218794589162296665100822312890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F04AtanP3 * (q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (2238862766220951240590103850739296148483790141218794589162296665100822312890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2238862766220951240590103850739296148483790141218794589162296665100822312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2238862766220951240590103850739296148483790141218794589162296665100822312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F04AtanP3 * (q11EdgeS001G004082F04AtanDown ^ 2)) = q11EdgeS001G004082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04AtanDown ^ 2) 3 q11EdgeS001G004082F04AtanP3 q11EdgeS001G004082F04AtanP4 q11EdgeS001G004082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7e3868ed7babf95f : q11EdgeS001G004082F04AtanP5 = N3.frac (86603280300570328204810779809412553806806881667530585598599189628523091483904171142711756337890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanP5_exact : (q11EdgeS001G004082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G004082F04AtanP5 = N3.frac (86603280300570328204810779809412553806806881667530585598599189628523091483904171142711756337890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7e3868ed7babf95f
  have hBridge2 : q11EdgeS001G004082F04AtanP4 = N3.frac (2238862766220951240590103850739296148483790141218794589162296665100822312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b4badeb4f4240e7c
  have hBridge3 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge10 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2238862766220951240590103850739296148483790141218794589162296665100822312890625 : Int) * (38681817218636764225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (86603280300570328204810779809412553806806881667530585598599189628523091483904171142711756337890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F04AtanP4 * (q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (86603280300570328204810779809412553806806881667530585598599189628523091483904171142711756337890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86603280300570328204810779809412553806806881667530585598599189628523091483904171142711756337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (86603280300570328204810779809412553806806881667530585598599189628523091483904171142711756337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F04AtanP4 * (q11EdgeS001G004082F04AtanDown ^ 2)) = q11EdgeS001G004082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04AtanDown ^ 2) 4 q11EdgeS001G004082F04AtanP4 q11EdgeS001G004082F04AtanP5 q11EdgeS001G004082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e3ec87a2ba24e3f : q11EdgeS001G004082F04AtanP6 = N3.frac (3349972259121027407435811084961073259786480113418035341279208791055939718142108081413518691033994419848667011962890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanP6_exact : (q11EdgeS001G004082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G004082F04AtanP6 = N3.frac (3349972259121027407435811084961073259786480113418035341279208791055939718142108081413518691033994419848667011962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5e3ec87a2ba24e3f
  have hBridge2 : q11EdgeS001G004082F04AtanP5 = N3.frac (86603280300570328204810779809412553806806881667530585598599189628523091483904171142711756337890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7e3868ed7babf95f
  have hBridge3 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6219470815 : Int) * (6219470815 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (38681817218636764225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F04AtanDown ^ 2) = (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanDown) := pow_two q11EdgeS001G004082F04AtanDown
  have hBridge10 : (q11EdgeS001G004082F04AtanDown ^ 2) = N3.frac (38681817218636764225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86603280300570328204810779809412553806806881667530585598599189628523091483904171142711756337890625 : Int) * (38681817218636764225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3349972259121027407435811084961073259786480113418035341279208791055939718142108081413518691033994419848667011962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F04AtanP5 * (q11EdgeS001G004082F04AtanDown ^ 2)) = N3.frac (3349972259121027407435811084961073259786480113418035341279208791055939718142108081413518691033994419848667011962890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3349972259121027407435811084961073259786480113418035341279208791055939718142108081413518691033994419848667011962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3349972259121027407435811084961073259786480113418035341279208791055939718142108081413518691033994419848667011962890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F04AtanP5 * (q11EdgeS001G004082F04AtanDown ^ 2)) = q11EdgeS001G004082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F04AtanDown ^ 2) 5 q11EdgeS001G004082F04AtanP5 q11EdgeS001G004082F04AtanP6 q11EdgeS001G004082F04AtanP5_exact hBridge19
def q11EdgeS001G004082F04AtanSeries : QI := ⟨((42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885 : Rat) / (9009 * 2 ^ 507)), ((42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G004082F04AtanShifted : QI := ⟨((42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885 : Rat) / (9009 * 2 ^ 507)), ((42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G004082F04AtanPositive : QI := ⟨((561390815707282158819620866599430813120717723283492882859885952839290829172863519438571070232965167041805696964873502487592170613309587200592782655090740844128812737601221 : Rat) / (859165191650390625 * 2 ^ 507)), ((561390815707609563324779750769387866721352211113956744904626321737646830780387553474033663491251821516910170039384108913481703630494306403029080108530628297766046423212347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G004082F04AtanValue : QI := ⟨((857335207591 : Rat) / 549755813888), ((107166900949 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_2f994e396fc2f287 : q11EdgeS001G004082F04AtanSeries.lo = N3.frac (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52b77de270b793ba : q11EdgeS001G004082F04AtanSeries.hi = N3.frac (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanSeries_exact : atser q11EdgeS001G004082F04AtanRatio = q11EdgeS001G004082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082F04AtanRatio q11EdgeS001G004082F04AtanDown q11EdgeS001G004082F04AtanUp q11EdgeS001G004082F04AtanH0 q11EdgeS001G004082F04AtanP6 q11EdgeS001G004082F04AtanSeries
    q11EdgeS001G004082F04AtanDown_exact q11EdgeS001G004082F04AtanUp_exact q11EdgeS001G004082F04AtanH0_exact q11EdgeS001G004082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F04AtanDown = N3.frac (6219470815) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G004082F04AtanUp = N3.frac (12438941631) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082F04AtanH0 = N3.frac (1747483229423467824712667693010394108842521884087033297703388611528789867279026856507578227165397871825697044225929344257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ca015f4a4fe2716b
  have hBridge7 : q11EdgeS001G004082F04AtanP6 = N3.frac (3349972259121027407435811084961073259786480113418035341279208791055939718142108081413518691033994419848667011962890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5e3ec87a2ba24e3f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6219470815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6219470815 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6219470815 : Int) * (1747483229423467824712667693010394108842521884087033297703388611528789867279026856507578227165397871825697044225929344257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (10868420945101207411891972477471525651593998289078116514999431996006681111809630995650075610184632241683033533594931822858499359455 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanH0) = N3.frac (10868420945101207411891972477471525651593998289078116514999431996006681111809630995650075610184632241683033533594931822858499359455) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6219470815 : Int) * (3349972259121027407435811084961073259786480113418035341279208791055939718142108081413518691033994419848667011962890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (20835054696662847513362141028768880550318926196981360699724603842263850109384167234927023445342930467121641197556454105224609375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanP6) = N3.frac (20835054696662847513362141028768880550318926196981360699724603842263850109384167234927023445342930467121641197556454105224609375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20835054696662847513362141028768880550318926196981360699724603842263850109384167234927023445342930467121641197556454105224609375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (20835054696662847513362141028768880550318926196981360699724603842263850109384167234927023445342930467121641197556454105224609375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanP6) / (13 : Rat)) = N3.frac (20835054696662847513362141028768880550318926196981360699724603842263850109384167234927023445342930467121641197556454105224609375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((10868420945101207411891972477471525651593998289078116514999431996006681111809630995650075610184632241683033533594931822858499359455 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (20835054696662847513362141028768880550318926196981360699724603842263850109384167234927023445342930467121641197556454105224609375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanH0) - ((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanP6) / (13 : Rat))) = N3.frac (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((10868420945101207411891972477471525651593998289078116514999431996006681111809630995650075610184632241683033533594931822858499359455 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (20835054696662847513362141028768880550318926196981360699724603842263850109384167234927023445342930467121641197556454105224609375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (42702122771663159363511062814694556145002541302598285329690844989867329404304142208734785096796929959452833839661578686824694335669458683859852918109902635 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanH0) + ((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanP6) / (13 : Rat))) = N3.frac (42702122771663159363511062814694556145002541302598285329690844989867329404304142208734785096796929959452833839661578686824694335669458683859852918109902635) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12438941631 : Int) * 549755813888 - (6219470815 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G004082F04AtanUp - q11EdgeS001G004082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((42702122771663159363511062814694556145002541302598285329690844989867329404304142208734785096796929959452833839661578686824694335669458683859852918109902635 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanH0) + ((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G004082F04AtanUp - q11EdgeS001G004082F04AtanDown)) = N3.frac (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082F04AtanSeries.lo = N3.frac (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f994e396fc2f287
  have hBridge52 : q11EdgeS001G004082F04AtanSeries.hi = N3.frac (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52b77de270b793ba
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanH0) - ((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanP6) / (13 : Rat))) = q11EdgeS001G004082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanH0) + ((q11EdgeS001G004082F04AtanDown * q11EdgeS001G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G004082F04AtanUp - q11EdgeS001G004082F04AtanDown)) = q11EdgeS001G004082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad6cebe5fd0a1228 : q11EdgeS001G004082F04AtanShifted.lo = N3.frac (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3559cf9e4944dcc9 : q11EdgeS001G004082F04AtanShifted.hi = N3.frac (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanShifted_exact : atanS q11EdgeS001G004082F04AtanReduced = q11EdgeS001G004082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082F04AtanReduced q11EdgeS001G004082F04AtanRatio q11EdgeS001G004082F04AtanIndex q11EdgeS001G004082F04AtanSeries q11EdgeS001G004082F04AtanShifted
    q11EdgeS001G004082F04AtanIndex_exact q11EdgeS001G004082F04AtanRatio_exact q11EdgeS001G004082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F04AtanSeries.lo = N3.frac (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f994e396fc2f287
  have hBridge5 : q11EdgeS001G004082F04AtanSeries.hi = N3.frac (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52b77de270b793ba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082F04AtanSeries.lo) = N3.frac (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082F04AtanSeries.hi) = N3.frac (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082F04AtanShifted.lo = N3.frac (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad6cebe5fd0a1228
  have hBridge17 : q11EdgeS001G004082F04AtanShifted.hi = N3.frac (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3559cf9e4944dcc9
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082F04AtanSeries.lo) = q11EdgeS001G004082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082F04AtanSeries.hi) = q11EdgeS001G004082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2de4e35268b3aae2 : q11EdgeS001G004082F04AtanPositive.lo = N3.frac (561390815707282158819620866599430813120717723283492882859885952839290829172863519438571070232965167041805696964873502487592170613309587200592782655090740844128812737601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9736d764a46b12d2 : q11EdgeS001G004082F04AtanPositive.hi = N3.frac (561390815707609563324779750769387866721352211113956744904626321737646830780387553474033663491251821516910170039384108913481703630494306403029080108530628297766046423212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F04AtanPositive_exact : atanP q11EdgeS001G004082F04AtanMagnitude = q11EdgeS001G004082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082F04AtanMagnitude q11EdgeS001G004082F04AtanReduced q11EdgeS001G004082F04AtanShifted q11EdgeS001G004082F04AtanPositive
    q11EdgeS001G004082F04AtanReduced_exact q11EdgeS001G004082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F04AtanMagnitude = N3.frac (2159834734642664852861) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (1 : Int) * 24434537587500000000 < (2159834734642664852861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2135400197055164852860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082F04AtanShifted.lo = N3.frac (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad6cebe5fd0a1228
  have hBridge24 : q11EdgeS001G004082F04AtanShifted.hi = N3.frac (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3559cf9e4944dcc9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (42702122775096244408652270579894361985237726269454867442394546784067786563638245479612137205154332020304762449058414724724200227474279339730788973081138987 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561390815707282158819620866599430813120717723283492882859885952839290829172863519438571070232965167041805696964873502487592170613309587200592782655090740844128812737601221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082F04AtanShifted.hi) = N3.frac (561390815707282158819620866599430813120717723283492882859885952839290829172863519438571070232965167041805696964873502487592170613309587200592782655090740844128812737601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (42702122771663159363511033937308746570295887782670819456022402247835620388138212390433859719100678352997046230807083441523066905074758870614463076801308885 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561390815707609563324779750769387866721352211113956744904626321737646830780387553474033663491251821516910170039384108913481703630494306403029080108530628297766046423212347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082F04AtanShifted.lo) = N3.frac (561390815707609563324779750769387866721352211113956744904626321737646830780387553474033663491251821516910170039384108913481703630494306403029080108530628297766046423212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082F04AtanPositive.lo = N3.frac (561390815707282158819620866599430813120717723283492882859885952839290829172863519438571070232965167041805696964873502487592170613309587200592782655090740844128812737601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2de4e35268b3aae2
  have hBridge46 : q11EdgeS001G004082F04AtanPositive.hi = N3.frac (561390815707609563324779750769387866721352211113956744904626321737646830780387553474033663491251821516910170039384108913481703630494306403029080108530628297766046423212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9736d764a46b12d2
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (561390815707282158819620866599430813120717723283492882859885952839290829172863519438571070232965167041805696964873502487592170613309587200592782655090740844128812737601221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561390815707282158819620866599430813120717723283492882859885952839290829172863519438571070232965167041805696964873502487592170613309587200592782655090740844128812737601221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082F04AtanShifted.hi) = q11EdgeS001G004082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (561390815707609563324779750769387866721352211113956744904626321737646830780387553474033663491251821516910170039384108913481703630494306403029080108530628297766046423212347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561390815707609563324779750769387866721352211113956744904626321737646830780387553474033663491251821516910170039384108913481703630494306403029080108530628297766046423212347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082F04AtanShifted.lo) = q11EdgeS001G004082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082F04AtanValue_exact : atanI q11EdgeS001G004082F04AtanArgument = q11EdgeS001G004082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082F04AtanArgument q11EdgeS001G004082F04AtanMagnitude q11EdgeS001G004082F04AtanPositive q11EdgeS001G004082F04AtanValue
    q11EdgeS001G004082F04AtanMagnitude_exact q11EdgeS001G004082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F04AtanArgument = N3.frac (2159834734642664852861) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (0 : Int) * 24434537587500000000 ≤ (2159834734642664852861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159834734642664852861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082F04AtanPositive.lo = N3.frac (561390815707282158819620866599430813120717723283492882859885952839290829172863519438571070232965167041805696964873502487592170613309587200592782655090740844128812737601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2de4e35268b3aae2
  have hBridge10 : q11EdgeS001G004082F04AtanPositive.hi = N3.frac (561390815707609563324779750769387866721352211113956744904626321737646830780387553474033663491251821516910170039384108913481703630494306403029080108530628297766046423212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9736d764a46b12d2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714670415182 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (561390815707282158819620866599430813120717723283492882859885952839290829172863519438571070232965167041805696964873502487592170613309587200592782655090740844128812737601221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 356624796730444678881049349367426025572244847786619747907511022330768633385592205568950682033874461426064844460389681746376487074242589019675363873352785742201263275114496 rfl
  have hInt13 : (561390815707282158819620866599430813120717723283492882859885952839290829172863519438571070232965167041805696964873502487592170613309587200592782655090740844128812737601221 : Int) * 1099511627776 < ((1714670415182 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3360261698954028479165811505618905608415896754419933348042834299823033750756830868346440302112727926624830067261547254136675330809675458076549030122414257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G004082F04AtanPositive.lo) = N3.frac (1714670415182) 1099511627776 := root129_rdn_cert (1714670415182 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714670415184 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (561390815707609563324779750769387866721352211113956744904626321737646830780387553474033663491251821516910170039384108913481703630494306403029080108530628297766046423212347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 356624798709486494738152828940888635268967781201566813382088383527800317622745191708616622437281329887295375839424409231130515813408202520137675684792127210190240871350271 rfl
  have hInt17 : (561390815707609563324779750769387866721352211113956744904626321737646830780387553474033663491251821516910170039384108913481703630494306403029080108530628297766046423212347 : Int) * 1099511627776 ≤ (1714670415184 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3360259719912212622062331932156295911692963339472867873465473102791349513603844728680499898705859465394298688226819769382646591644061957614237218683072789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G004082F04AtanPositive.hi) = N3.frac (1714670415184) 1099511627776 := root129_rup_cert (1714670415184 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082F04AtanValue.lo = N3.frac (857335207591) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G004082F04AtanValue.hi = N3.frac (107166900949) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714670415182 : Int) * 549755813888 = (857335207591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082F04AtanPositive.lo) = q11EdgeS001G004082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714670415184 : Int) * 68719476736 = (107166900949 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082F04AtanPositive.hi) = q11EdgeS001G004082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082F04 : EV := ⟨⟨((7208779299221 : Rat) / 1099511627776), ((3604389649725 : Rat) / 549755813888)⟩, ⟨((4248691820435 : Rat) / 2199023255552), ((4248691820501 : Rat) / 2199023255552)⟩, ⟨((857335207591 : Rat) / 549755813888), ((107166900949 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G004082F04AtU_exact : edge q11EdgeS001G004082F04U q11EdgeS001G004082Y = q11EdgeS001G004082F04 := by
  refine q11Edge082_exact q11EdgeS001G004082F04U q11EdgeS001G004082Y q11EdgeS001G004082F04LogArgument q11EdgeS001G004082F04AtanArgument q11EdgeS001G004082F04LogValue q11EdgeS001G004082F04AtanValue q11EdgeS001G004082F04
    q11EdgeS001G004082F04LogArgument_exact q11EdgeS001G004082F04AtanArgument_exact q11EdgeS001G004082F04LogValue_exact q11EdgeS001G004082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F04U = N3.frac (2159834734642664852861) (312864323564914445000) := rfl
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
  have hInt17 : 0 < (312864323564914445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312864323564914444999 rfl
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (2159834734642664852861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159834734642664852861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082F04LogValue.lo = N3.frac (4248691820435) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G004082F04LogValue.hi = N3.frac (4248691820501) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248691820435 : Int) * (2199023255552 : Int) = (4248691820435 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.lo) = N3.frac (4248691820435) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248691820501 : Int) * (2199023255552 : Int) = (4248691820501 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.hi) = N3.frac (4248691820501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082F04AtanValue.lo = N3.frac (857335207591) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G004082F04AtanValue.hi = N3.frac (107166900949) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248691820435 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049668564883 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049668564883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2159834734642664852861 : Int) * (2049668564883 : Int) * (687995923351792473248251248640000 : Int) = (4426945360939485992786350226680263 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.lo) - (1 : Rat))) = N3.frac (4426945360939485992786350226680263) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (857335207591 : Int) * (1074993630237175739450392576 : Int) = (130928683468558780166953125 : Int) * 62572864712982889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082F04AtanValue.lo) = N3.frac (130928683468558780166953125) (1074993630237175739450392576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4426945360939485992786350226680263 : Int) * 1074993630237175739450392576 + (130928683468558780166953125 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (4510739718359363612093200226680263 : Int) * 687995923351792473248251248640000 * 1074993630237175739450392576 := rfl
  have hBridge57 : ((q11EdgeS001G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F04AtanValue.lo)) = N3.frac (4510739718359363612093200226680263) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248691820501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049668564949 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049668564949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2159834734642664852861 : Int) * (2049668564949 : Int) * (687995923351792473248251248640000 : Int) = (4426945361082035085272766106969089 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.hi) - (1 : Rat))) = N3.frac (4426945361082035085272766106969089) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134374203779646967431299072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (107166900949 : Int) * (134374203779646967431299072 : Int) = (16366085433588937003359375 : Int) * 62572864712982889 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082F04AtanValue.hi) = N3.frac (16366085433588937003359375) (134374203779646967431299072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134374203779646967431299072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4426945361082035085272766106969089 : Int) * 134374203779646967431299072 + (16366085433588937003359375 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (4510739718502010442729966106969089 : Int) * 687995923351792473248251248640000 * 134374203779646967431299072 := rfl
  have hBridge77 : ((q11EdgeS001G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F04AtanValue.hi)) = N3.frac (4510739718502010442729966106969089) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7208779299221 : Int) * 687995923351792473248251248640000 ≤ (4510739718359363612093200226680263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320302507306594123510726512345088 rfl
  have hInt80 : (4510739718359363612093200226680263 : Int) * 1099511627776 < ((7208779299221 : Int)+1) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367693416045198349737524736294911 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F04AtanValue.lo))) = N3.frac (7208779299221) 1099511627776 := root129_rdn_cert (7208779299221 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7208779299450 : Int)-1) * 687995923351792473248251248640000 < (4510739718502010442729966106969089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299080933615749851494070106456063 rfl
  have hInt84 : (4510739718502010442729966106969089 : Int) * 1099511627776 ≤ (7208779299450 : Int) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388914989736042621754181142183936 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F04AtanValue.hi))) = N3.frac (7208779299450) 1099511627776 := root129_rup_cert (7208779299450 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082F04.g.lo = N3.frac (7208779299221) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7208779299221 : Int) * 1099511627776 = (7208779299221 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F04AtanValue.lo))) = q11EdgeS001G004082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082F04.g.hi = N3.frac (3604389649725) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7208779299450 : Int) * 549755813888 = (3604389649725 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F04AtanValue.hi))) = q11EdgeS001G004082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082F04.l.lo = N3.frac (4248691820435) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248691820435 : Int) * 2199023255552 = (4248691820435 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.lo) = q11EdgeS001G004082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082F04.l.hi = N3.frac (4248691820501) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248691820501 : Int) * 2199023255552 = (4248691820501 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F04LogValue.hi) = q11EdgeS001G004082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082F04.a.lo = N3.frac (857335207591) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857335207591 : Int) * 549755813888 = (857335207591 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G004082F04AtanValue.lo = q11EdgeS001G004082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082F04.a.hi = N3.frac (107166900949) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107166900949 : Int) * 68719476736 = (107166900949 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G004082F04AtanValue.hi = q11EdgeS001G004082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082F04_exact : edge (q11EdgeS001G004082X + frequencyEdge 4) q11EdgeS001G004082Y = q11EdgeS001G004082F04 := by
  rw [q11EdgeS001G004082F04U_exact]
  exact q11EdgeS001G004082F04AtU_exact

end Li2Lean.P0.Q11Data
end
