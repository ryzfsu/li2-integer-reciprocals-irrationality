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
def q11EdgeS001G004082F02U : Rat := ((1534106087512835962861 : Rat) / 312864323564914445000)
def q11EdgeS001G004082F02LogArgument : Rat := ((2354078534371056064098289044617568971305321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082F02AtanArgument : Rat := ((1534106087512835962861 : Rat) / 24434537587500000000)
theorem q11EdgeS001G004082F02U_exact : q11EdgeS001G004082X + frequencyEdge 2 = q11EdgeS001G004082F02U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 2 + (5 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (1534106087512835962861 : Int) * 312864323564914445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G004082X + frequencyEdge 2) = N3.frac (1534106087512835962861) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082F02U = N3.frac (1534106087512835962861) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1534106087512835962861 : Int) * 312864323564914445000 = (1534106087512835962861 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X + frequencyEdge 2) = q11EdgeS001G004082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082F02LogArgument_exact : q11EdgeS001G004082F02U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082F02LogArgument := by
  have hBridge1 : q11EdgeS001G004082F02U = N3.frac (1534106087512835962861) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1534106087512835962861 : Int) * (1534106087512835962861 : Int) * (97884084959731480094819800169658025000000 : Int) = (2353481487743941113778132794617568971305321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082F02U * q11EdgeS001G004082F02U) = N3.frac (2353481487743941113778132794617568971305321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02U ^ 2) = (q11EdgeS001G004082F02U * q11EdgeS001G004082F02U) := pow_two q11EdgeS001G004082F02U
  have hBridge8 : (q11EdgeS001G004082F02U ^ 2) = N3.frac (2353481487743941113778132794617568971305321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2353481487743941113778132794617568971305321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (2354078534371056064098289044617568971305321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082F02U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (2354078534371056064098289044617568971305321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082F02LogArgument = N3.frac (2354078534371056064098289044617568971305321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2354078534371056064098289044617568971305321 : Int) * 97884084959731480094819800169658025000000 = (2354078534371056064098289044617568971305321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082F02U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082F02AtanArgument_exact : q11EdgeS001G004082F02U / q11EdgeS001G004082Y = q11EdgeS001G004082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G004082F02U = N3.frac (1534106087512835962861) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1534106087512835962861 : Int) * 62572864712982889 * (24434537587500000000 : Int) = (1534106087512835962861 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082F02U / q11EdgeS001G004082Y) = N3.frac (1534106087512835962861) (24434537587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082F02AtanArgument = N3.frac (1534106087512835962861) (24434537587500000000) := rfl
  have hInt10 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534106087512835962861 : Int) * 24434537587500000000 = (1534106087512835962861 : Int) * 24434537587500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082F02U / q11EdgeS001G004082Y) = q11EdgeS001G004082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082F02LogK : Int := 5
def q11EdgeS001G004082F02LogDown : Rat := ((826339875087 : Rat) / 1099511627776)
def q11EdgeS001G004082F02LogUp : Rat := ((51646242193 : Rat) / 68719476736)
def q11EdgeS001G004082F02LogY : Rat := ((-273171752689 : Rat) / 1925851502863)
theorem q11EdgeS001G004082F02LogK_exact : logRed q11EdgeS001G004082F02LogArgument = q11EdgeS001G004082F02LogK := by
  have hBridge1 : q11EdgeS001G004082F02LogArgument = N3.frac (2354078534371056064098289044617568971305321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (33616444635961749078586912275651231789081 : Int) * 2354078534371056064098289044617568971305321 + (-808463916804720899348086969703293282119389 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082F02LogArgument.num = (2354078534371056064098289044617568971305321 : Int) ∧ q11EdgeS001G004082F02LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (33616444635961749078586912275651231789081) (-808463916804720899348086969703293282119389) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2354078534371056064098289044617568971305321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2354078534371056064098289044617568971305321 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2354078534371056064098289044617568971305321 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1566145359355703681517116802714528400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2354078534371056064098289044617568971305321 : Int) * 1 * (1566145359355703681517116802714528400000000 : Int) = (2354078534371056064098289044617568971305321 : Int) * 97884084959731480094819800169658025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082F02LogArgument / pow2z (4 : Int)) = N3.frac (2354078534371056064098289044617568971305321) (1566145359355703681517116802714528400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1566145359355703681517116802714528400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566145359355703681517116802714528399999999 rfl
  have hInt41 : (4 : Int) * 1566145359355703681517116802714528400000000 < (2354078534371056064098289044617568971305321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797654165690353466226399922994593313915962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G004082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G004082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2354078534371056064098289044617568971305321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G004082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G004082F02LogDown_exact : rdn (q11EdgeS001G004082F02LogArgument / pow2z q11EdgeS001G004082F02LogK) = q11EdgeS001G004082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G004082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F02LogArgument = N3.frac (2354078534371056064098289044617568971305321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3132290718711407363034233605429056800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2354078534371056064098289044617568971305321 : Int) * 1 * (3132290718711407363034233605429056800000000 : Int) = (2354078534371056064098289044617568971305321 : Int) * 97884084959731480094819800169658025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F02LogArgument / pow2z q11EdgeS001G004082F02LogK) = N3.frac (2354078534371056064098289044617568971305321) (3132290718711407363034233605429056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3132290718711407363034233605429056800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826339875087 : Int) * 3132290718711407363034233605429056800000000 ≤ (2354078534371056064098289044617568971305321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2706403445184922288986709895635386600196096 rfl
  have hInt18 : (2354078534371056064098289044617568971305321 : Int) * 1099511627776 < ((826339875087 : Int)+1) * 3132290718711407363034233605429056800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 425887273526485074047523709793670199803903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082F02LogArgument / pow2z q11EdgeS001G004082F02LogK)) = N3.frac (826339875087) 1099511627776 := root129_rdn_cert (826339875087 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082F02LogDown = N3.frac (826339875087) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826339875087 : Int) * 1099511627776 = (826339875087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082F02LogArgument / pow2z q11EdgeS001G004082F02LogK)) = q11EdgeS001G004082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082F02LogUp_exact : rup (q11EdgeS001G004082F02LogArgument / pow2z q11EdgeS001G004082F02LogK) = q11EdgeS001G004082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G004082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G004082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F02LogArgument = N3.frac (2354078534371056064098289044617568971305321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3132290718711407363034233605429056800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2354078534371056064098289044617568971305321 : Int) * 1 * (3132290718711407363034233605429056800000000 : Int) = (2354078534371056064098289044617568971305321 : Int) * 97884084959731480094819800169658025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F02LogArgument / pow2z q11EdgeS001G004082F02LogK) = N3.frac (2354078534371056064098289044617568971305321) (3132290718711407363034233605429056800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3132290718711407363034233605429056800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826339875088 : Int)-1) * 3132290718711407363034233605429056800000000 < (2354078534371056064098289044617568971305321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2706403445184922288986709895635386600196095 rfl
  have hInt18 : (2354078534371056064098289044617568971305321 : Int) * 1099511627776 ≤ (826339875088 : Int) * 3132290718711407363034233605429056800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425887273526485074047523709793670199803904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082F02LogArgument / pow2z q11EdgeS001G004082F02LogK)) = N3.frac (826339875088) 1099511627776 := root129_rup_cert (826339875088 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082F02LogUp = N3.frac (51646242193) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826339875088 : Int) * 68719476736 = (51646242193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082F02LogArgument / pow2z q11EdgeS001G004082F02LogK)) = q11EdgeS001G004082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082F02LogY_exact : logCoordinate q11EdgeS001G004082F02LogDown = q11EdgeS001G004082F02LogY := by
  have hBridge1 : q11EdgeS001G004082F02LogDown = N3.frac (826339875087) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826339875087 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273171752689 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082F02LogDown - (1 : Rat)) = N3.frac (-273171752689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826339875087 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925851502863 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082F02LogDown + (1 : Rat)) = N3.frac (1925851502863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273171752689 : Int) * 1099511627776 * (1925851502863 : Int) = (-273171752689 : Int) * 1099511627776 * (1925851502863 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082F02LogDown - (1 : Rat)) / (q11EdgeS001G004082F02LogDown + (1 : Rat))) = N3.frac (-273171752689) (1925851502863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082F02LogDown = ((q11EdgeS001G004082F02LogDown - (1 : Rat)) / (q11EdgeS001G004082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082F02LogDown = N3.frac (-273171752689) (1925851502863) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt23 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273171752689 : Int) * 1925851502863 = (-273171752689 : Int) * 1925851502863 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082F02LogDown = q11EdgeS001G004082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082F02LogH0 : Rat := ((222575259819315099512104149201417564034536033381698389268305923243838682253053445188929287718928897529745087261015631293580612 : Rat) / 221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435)
def q11EdgeS001G004082F02LogH1 : Rat := ((20112158570375889444857563961695974107458623721851408685806208731362830425317062011919759596019286537 : Rat) / 59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115)
def q11EdgeS001G004082F02LogH2 : Rat := ((3261160482646745694870925823637851969479714680609886509629129260963359106592 : Rat) / 16071164066365559847271247388796764938724540262411646789342624424202477751835)
def q11EdgeS001G004082F02LogH3 : Rat := ((125772995134598593583513805270940093476080264612845 : Rat) / 866626044694383150250352005696496681079536354479743)
def q11EdgeS001G004082F02LogH4 : Rat := ((3769959034552823116158268 : Rat) / 33380136099717081274770921)
def q11EdgeS001G004082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082F02LogP1 : Rat := ((74622806467180178730721 : Rat) / 3708904011079675697196769)
def q11EdgeS001G004082F02LogP2 : Rat := ((5568563245038227907193158245120418230629179841 : Rat) / 13755968963402907146830984217404709223484704039361)
def q11EdgeS001G004082F02LogP3 : Rat := ((415541817334740515792544085717567500172720951666476266015976620595361 : Rat) / 51019568464652570943718245678719888694363619880671894569341664838738024609)
def q11EdgeS001G004082F02LogP4 : Rat := ((31008896613990679062859645611380891836117971385676281340099221372021740436005670132320785281 : Rat) / 189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321)
def q11EdgeS001G004082F02LogP5 : Rat := ((2313970890786625191882651817286353104827322146417069685582756152953822919699570594132193064357125791436936559317601 : Rat) / 701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849)
def q11EdgeS001G004082F02LogP6 : Rat := ((172675001953858853423953141776421952138572063094966832974717353448163085681374010977526915792100948103592709092267044809700113274094720321 : Rat) / 2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881)
theorem q11EdgeS001G004082F02LogH6_exact : hsum (q11EdgeS001G004082F02LogY ^ 2) 6 0 = q11EdgeS001G004082F02LogH6 := by
  have hBridge1 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt2 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge6 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge8 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082F02LogH5_exact : hsum (q11EdgeS001G004082F02LogY ^ 2) 5 1 = q11EdgeS001G004082F02LogH5 := by
  have hBridge1 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt2 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge6 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge8 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74622806467180178730721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3708904011079675697196769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH6)) = q11EdgeS001G004082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 5 0 q11EdgeS001G004082F02LogH6 q11EdgeS001G004082F02LogH5 q11EdgeS001G004082F02LogH6_exact hBridge32
theorem q11EdgeS001G004082F02LogH4_exact : hsum (q11EdgeS001G004082F02LogY ^ 2) 4 2 = q11EdgeS001G004082F02LogH4 := by
  have hBridge1 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt2 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge6 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge8 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F02LogH4 = N3.frac (3769959034552823116158268) (33380136099717081274770921) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74622806467180178730721 : Int) * (1 : Int) * (3708904011079675697196769 : Int) = (6783891497016379884611 : Int) * 3708904011079675697196769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH5) = N3.frac (6783891497016379884611) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33380136099717081274770921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3708904011079675697196769 + (6783891497016379884611 : Int) * 9) * (33380136099717081274770921 : Int) = (3769959034552823116158268 : Int) * 9 * 3708904011079675697196769 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH5)) = N3.frac (3769959034552823116158268) (33380136099717081274770921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33380136099717081274770921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33380136099717081274770921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3769959034552823116158268 : Int) * 33380136099717081274770921 = (3769959034552823116158268 : Int) * 33380136099717081274770921 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH5)) = q11EdgeS001G004082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 4 1 q11EdgeS001G004082F02LogH5 q11EdgeS001G004082F02LogH4 q11EdgeS001G004082F02LogH5_exact hBridge32
theorem q11EdgeS001G004082F02LogH3_exact : hsum (q11EdgeS001G004082F02LogY ^ 2) 3 3 = q11EdgeS001G004082F02LogH3 := by
  have hBridge1 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt2 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge6 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge8 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F02LogH3 = N3.frac (125772995134598593583513805270940093476080264612845) (866626044694383150250352005696496681079536354479743) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F02LogH4 = N3.frac (3769959034552823116158268) (33380136099717081274770921) := rfl
  have hInt19 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33380136099717081274770921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123803720670626164321478857956642383011362336354249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74622806467180178730721 : Int) * (3769959034552823116158268 : Int) * (123803720670626164321478857956642383011362336354249 : Int) = (281324923424632751719278187756815780673989751228 : Int) * 3708904011079675697196769 * 33380136099717081274770921 := rfl
  have hBridge23 : ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH4) = N3.frac (281324923424632751719278187756815780673989751228) (123803720670626164321478857956642383011362336354249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123803720670626164321478857956642383011362336354249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (866626044694383150250352005696496681079536354479743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123803720670626164321478857956642383011362336354249 + (281324923424632751719278187756815780673989751228 : Int) * 7) * (866626044694383150250352005696496681079536354479743 : Int) = (125772995134598593583513805270940093476080264612845 : Int) * 7 * 123803720670626164321478857956642383011362336354249 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH4)) = N3.frac (125772995134598593583513805270940093476080264612845) (866626044694383150250352005696496681079536354479743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (866626044694383150250352005696496681079536354479743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (866626044694383150250352005696496681079536354479743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125772995134598593583513805270940093476080264612845 : Int) * 866626044694383150250352005696496681079536354479743 = (125772995134598593583513805270940093476080264612845 : Int) * 866626044694383150250352005696496681079536354479743 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH4)) = q11EdgeS001G004082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 3 2 q11EdgeS001G004082F02LogH4 q11EdgeS001G004082F02LogH3 q11EdgeS001G004082F02LogH4_exact hBridge32
theorem q11EdgeS001G004082F02LogH2_exact : hsum (q11EdgeS001G004082F02LogY ^ 2) 2 4 = q11EdgeS001G004082F02LogH2 := by
  have hBridge1 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt2 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge6 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge8 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F02LogH2 = N3.frac (3261160482646745694870925823637851969479714680609886509629129260963359106592) (16071164066365559847271247388796764938724540262411646789342624424202477751835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F02LogH3 = N3.frac (125772995134598593583513805270940093476080264612845) (866626044694383150250352005696496681079536354479743) := rfl
  have hInt19 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (866626044694383150250352005696496681079536354479743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3214232813273111969454249477759352987744908052482329357868524884840495550367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74622806467180178730721 : Int) * (125772995134598593583513805270940093476080264612845 : Int) * (3214232813273111969454249477759352987744908052482329357868524884840495550367 : Int) = (9385533874726745083335269175699796346961325625511430352120875224572711245 : Int) * 3708904011079675697196769 * 866626044694383150250352005696496681079536354479743 := rfl
  have hBridge23 : ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH3) = N3.frac (9385533874726745083335269175699796346961325625511430352120875224572711245) (3214232813273111969454249477759352987744908052482329357868524884840495550367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3214232813273111969454249477759352987744908052482329357868524884840495550367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16071164066365559847271247388796764938724540262411646789342624424202477751835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3214232813273111969454249477759352987744908052482329357868524884840495550367 + (9385533874726745083335269175699796346961325625511430352120875224572711245 : Int) * 5) * (16071164066365559847271247388796764938724540262411646789342624424202477751835 : Int) = (3261160482646745694870925823637851969479714680609886509629129260963359106592 : Int) * 5 * 3214232813273111969454249477759352987744908052482329357868524884840495550367 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH3)) = N3.frac (3261160482646745694870925823637851969479714680609886509629129260963359106592) (16071164066365559847271247388796764938724540262411646789342624424202477751835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16071164066365559847271247388796764938724540262411646789342624424202477751835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16071164066365559847271247388796764938724540262411646789342624424202477751835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3261160482646745694870925823637851969479714680609886509629129260963359106592 : Int) * 16071164066365559847271247388796764938724540262411646789342624424202477751835 = (3261160482646745694870925823637851969479714680609886509629129260963359106592 : Int) * 16071164066365559847271247388796764938724540262411646789342624424202477751835 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH3)) = q11EdgeS001G004082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 2 3 q11EdgeS001G004082F02LogH3 q11EdgeS001G004082F02LogH2 q11EdgeS001G004082F02LogH3_exact hBridge32
theorem q11EdgeS001G004082F02LogH1_exact : hsum (q11EdgeS001G004082F02LogY ^ 2) 1 5 = q11EdgeS001G004082F02LogH1 := by
  have hBridge1 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt2 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge6 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge8 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F02LogH1 = N3.frac (20112158570375889444857563961695974107458623721851408685806208731362830425317062011919759596019286537) (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F02LogH2 = N3.frac (3261160482646745694870925823637851969479714680609886509629129260963359106592) (16071164066365559847271247388796764938724540262411646789342624424202477751835) := rfl
  have hInt19 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16071164066365559847271247388796764938724540262411646789342624424202477751835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74622806467180178730721 : Int) * (3261160482646745694870925823637851969479714680609886509629129260963359106592 : Int) * (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 : Int) = (243356947554964007672159306668363115988908748960162023556798164048064322044125658747978263104012832 : Int) * 3708904011079675697196769 * 16071164066365559847271247388796764938724540262411646789342624424202477751835 := rfl
  have hBridge23 : ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH2) = N3.frac (243356947554964007672159306668363115988908748960162023556798164048064322044125658747978263104012832) (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 + (243356947554964007672159306668363115988908748960162023556798164048064322044125658747978263104012832 : Int) * 3) * (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 : Int) = (20112158570375889444857563961695974107458623721851408685806208731362830425317062011919759596019286537 : Int) * 3 * 59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH2)) = N3.frac (20112158570375889444857563961695974107458623721851408685806208731362830425317062011919759596019286537) (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20112158570375889444857563961695974107458623721851408685806208731362830425317062011919759596019286537 : Int) * 59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 = (20112158570375889444857563961695974107458623721851408685806208731362830425317062011919759596019286537 : Int) * 59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH2)) = q11EdgeS001G004082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 1 4 q11EdgeS001G004082F02LogH2 q11EdgeS001G004082F02LogH1 q11EdgeS001G004082F02LogH2_exact hBridge32
theorem q11EdgeS001G004082F02LogH0_exact : hsum (q11EdgeS001G004082F02LogY ^ 2) 0 6 = q11EdgeS001G004082F02LogH0 := by
  have hBridge1 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt2 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge6 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge8 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F02LogH0 = N3.frac (222575259819315099512104149201417564034536033381698389268305923243838682253053445188929287718928897529745087261015631293580612) (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F02LogH1 = N3.frac (20112158570375889444857563961695974107458623721851408685806208731362830425317062011919759596019286537) (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115) := rfl
  have hInt19 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74622806467180178730721 : Int) * (20112158570375889444857563961695974107458623721851408685806208731362830425317062011919759596019286537 : Int) * (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 : Int) = (1500825716634399180689863873606748334109182392083070484973468251796668485363572558079077456284205871706479849551472663603177 : Int) * 3708904011079675697196769 * 59606404868462776311556213965082832974409144918673739986748231701944298309818809059515343998745821115 := rfl
  have hBridge23 : ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH1) = N3.frac (1500825716634399180689863873606748334109182392083070484973468251796668485363572558079077456284205871706479849551472663603177) (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 + (1500825716634399180689863873606748334109182392083070484973468251796668485363572558079077456284205871706479849551472663603177 : Int) * 1) * (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 : Int) = (222575259819315099512104149201417564034536033381698389268305923243838682253053445188929287718928897529745087261015631293580612 : Int) * 1 * 221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH1)) = N3.frac (222575259819315099512104149201417564034536033381698389268305923243838682253053445188929287718928897529745087261015631293580612) (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (222575259819315099512104149201417564034536033381698389268305923243838682253053445188929287718928897529745087261015631293580612 : Int) * 221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 = (222575259819315099512104149201417564034536033381698389268305923243838682253053445188929287718928897529745087261015631293580612 : Int) * 221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082F02LogY ^ 2) * q11EdgeS001G004082F02LogH1)) = q11EdgeS001G004082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 0 5 q11EdgeS001G004082F02LogH1 q11EdgeS001G004082F02LogH0 q11EdgeS001G004082F02LogH1_exact hBridge32
theorem q11EdgeS001G004082F02LogP0_exact : (q11EdgeS001G004082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082F02LogP0 := by
  have hBridge1 : q11EdgeS001G004082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082F02LogP1_exact : (q11EdgeS001G004082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082F02LogP1 := by
  have hBridge1 : q11EdgeS001G004082F02LogP1 = N3.frac (74622806467180178730721) (3708904011079675697196769) := rfl
  have hBridge2 : q11EdgeS001G004082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt4 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge8 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge10 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74622806467180178730721 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1 * 3708904011079675697196769 := rfl
  have hBridge15 : (q11EdgeS001G004082F02LogP0 * (q11EdgeS001G004082F02LogY ^ 2)) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74622806467180178730721 : Int) * 3708904011079675697196769 = (74622806467180178730721 : Int) * 3708904011079675697196769 := rfl
  have hBridge19 : (q11EdgeS001G004082F02LogP0 * (q11EdgeS001G004082F02LogY ^ 2)) = q11EdgeS001G004082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 0 q11EdgeS001G004082F02LogP0 q11EdgeS001G004082F02LogP1 q11EdgeS001G004082F02LogP0_exact hBridge19
theorem q11EdgeS001G004082F02LogP2_exact : (q11EdgeS001G004082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082F02LogP2 := by
  have hBridge1 : q11EdgeS001G004082F02LogP2 = N3.frac (5568563245038227907193158245120418230629179841) (13755968963402907146830984217404709223484704039361) := rfl
  have hBridge2 : q11EdgeS001G004082F02LogP1 = N3.frac (74622806467180178730721) (3708904011079675697196769) := rfl
  have hBridge3 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt4 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge8 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge10 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge9.trans hBridge8
  have hInt11 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13755968963402907146830984217404709223484704039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74622806467180178730721 : Int) * (74622806467180178730721 : Int) * (13755968963402907146830984217404709223484704039361 : Int) = (5568563245038227907193158245120418230629179841 : Int) * 3708904011079675697196769 * 3708904011079675697196769 := rfl
  have hBridge15 : (q11EdgeS001G004082F02LogP1 * (q11EdgeS001G004082F02LogY ^ 2)) = N3.frac (5568563245038227907193158245120418230629179841) (13755968963402907146830984217404709223484704039361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13755968963402907146830984217404709223484704039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13755968963402907146830984217404709223484704039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5568563245038227907193158245120418230629179841 : Int) * 13755968963402907146830984217404709223484704039361 = (5568563245038227907193158245120418230629179841 : Int) * 13755968963402907146830984217404709223484704039361 := rfl
  have hBridge19 : (q11EdgeS001G004082F02LogP1 * (q11EdgeS001G004082F02LogY ^ 2)) = q11EdgeS001G004082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 1 q11EdgeS001G004082F02LogP1 q11EdgeS001G004082F02LogP2 q11EdgeS001G004082F02LogP1_exact hBridge19
theorem q11EdgeS001G004082F02LogP3_exact : (q11EdgeS001G004082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082F02LogP3 := by
  have hBridge1 : q11EdgeS001G004082F02LogP3 = N3.frac (415541817334740515792544085717567500172720951666476266015976620595361) (51019568464652570943718245678719888694363619880671894569341664838738024609) := rfl
  have hBridge2 : q11EdgeS001G004082F02LogP2 = N3.frac (5568563245038227907193158245120418230629179841) (13755968963402907146830984217404709223484704039361) := rfl
  have hBridge3 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt4 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge8 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge10 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge9.trans hBridge8
  have hInt11 : (13755968963402907146830984217404709223484704039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51019568464652570943718245678719888694363619880671894569341664838738024609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5568563245038227907193158245120418230629179841 : Int) * (74622806467180178730721 : Int) * (51019568464652570943718245678719888694363619880671894569341664838738024609 : Int) = (415541817334740515792544085717567500172720951666476266015976620595361 : Int) * 13755968963402907146830984217404709223484704039361 * 3708904011079675697196769 := rfl
  have hBridge15 : (q11EdgeS001G004082F02LogP2 * (q11EdgeS001G004082F02LogY ^ 2)) = N3.frac (415541817334740515792544085717567500172720951666476266015976620595361) (51019568464652570943718245678719888694363619880671894569341664838738024609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51019568464652570943718245678719888694363619880671894569341664838738024609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51019568464652570943718245678719888694363619880671894569341664838738024609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (415541817334740515792544085717567500172720951666476266015976620595361 : Int) * 51019568464652570943718245678719888694363619880671894569341664838738024609 = (415541817334740515792544085717567500172720951666476266015976620595361 : Int) * 51019568464652570943718245678719888694363619880671894569341664838738024609 := rfl
  have hBridge19 : (q11EdgeS001G004082F02LogP2 * (q11EdgeS001G004082F02LogY ^ 2)) = q11EdgeS001G004082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 2 q11EdgeS001G004082F02LogP2 q11EdgeS001G004082F02LogP3 q11EdgeS001G004082F02LogP2_exact hBridge19
theorem q11EdgeS001G004082F02LogP4_exact : (q11EdgeS001G004082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082F02LogP4 := by
  have hBridge1 : q11EdgeS001G004082F02LogP4 = N3.frac (31008896613990679062859645611380891836117971385676281340099221372021740436005670132320785281) (189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321) := rfl
  have hBridge2 : q11EdgeS001G004082F02LogP3 = N3.frac (415541817334740515792544085717567500172720951666476266015976620595361) (51019568464652570943718245678719888694363619880671894569341664838738024609) := rfl
  have hBridge3 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt4 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge8 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge10 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge9.trans hBridge8
  have hInt11 : (51019568464652570943718245678719888694363619880671894569341664838738024609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (415541817334740515792544085717567500172720951666476266015976620595361 : Int) * (74622806467180178730721 : Int) * (189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321 : Int) = (31008896613990679062859645611380891836117971385676281340099221372021740436005670132320785281 : Int) * 51019568464652570943718245678719888694363619880671894569341664838738024609 * 3708904011079675697196769 := rfl
  have hBridge15 : (q11EdgeS001G004082F02LogP3 * (q11EdgeS001G004082F02LogY ^ 2)) = N3.frac (31008896613990679062859645611380891836117971385676281340099221372021740436005670132320785281) (189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31008896613990679062859645611380891836117971385676281340099221372021740436005670132320785281 : Int) * 189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321 = (31008896613990679062859645611380891836117971385676281340099221372021740436005670132320785281 : Int) * 189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321 := rfl
  have hBridge19 : (q11EdgeS001G004082F02LogP3 * (q11EdgeS001G004082F02LogY ^ 2)) = q11EdgeS001G004082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 3 q11EdgeS001G004082F02LogP3 q11EdgeS001G004082F02LogP4 q11EdgeS001G004082F02LogP3_exact hBridge19
theorem q11EdgeS001G004082F02LogP5_exact : (q11EdgeS001G004082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082F02LogP5 := by
  have hBridge1 : q11EdgeS001G004082F02LogP5 = N3.frac (2313970890786625191882651817286353104827322146417069685582756152953822919699570594132193064357125791436936559317601) (701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849) := rfl
  have hBridge2 : q11EdgeS001G004082F02LogP4 = N3.frac (31008896613990679062859645611380891836117971385676281340099221372021740436005670132320785281) (189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321) := rfl
  have hBridge3 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt4 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge8 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge10 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge9.trans hBridge8
  have hInt11 : (189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31008896613990679062859645611380891836117971385676281340099221372021740436005670132320785281 : Int) * (74622806467180178730721 : Int) * (701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849 : Int) = (2313970890786625191882651817286353104827322146417069685582756152953822919699570594132193064357125791436936559317601 : Int) * 189226682122104051782718139571691533252092523551345206307137243498235867650218441458778869837288321 * 3708904011079675697196769 := rfl
  have hBridge15 : (q11EdgeS001G004082F02LogP4 * (q11EdgeS001G004082F02LogY ^ 2)) = N3.frac (2313970890786625191882651817286353104827322146417069685582756152953822919699570594132193064357125791436936559317601) (701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2313970890786625191882651817286353104827322146417069685582756152953822919699570594132193064357125791436936559317601 : Int) * 701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849 = (2313970890786625191882651817286353104827322146417069685582756152953822919699570594132193064357125791436936559317601 : Int) * 701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849 := rfl
  have hBridge19 : (q11EdgeS001G004082F02LogP4 * (q11EdgeS001G004082F02LogY ^ 2)) = q11EdgeS001G004082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 4 q11EdgeS001G004082F02LogP4 q11EdgeS001G004082F02LogP5 q11EdgeS001G004082F02LogP4_exact hBridge19
theorem q11EdgeS001G004082F02LogP6_exact : (q11EdgeS001G004082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082F02LogP6 := by
  have hBridge1 : q11EdgeS001G004082F02LogP6 = N3.frac (172675001953858853423953141776421952138572063094966832974717353448163085681374010977526915792100948103592709092267044809700113274094720321) (2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881) := rfl
  have hBridge2 : q11EdgeS001G004082F02LogP5 = N3.frac (2313970890786625191882651817286353104827322146417069685582756152953822919699570594132193064357125791436936559317601) (701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849) := rfl
  have hBridge3 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hInt4 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge8 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge10 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge9.trans hBridge8
  have hInt11 : (701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2313970890786625191882651817286353104827322146417069685582756152953822919699570594132193064357125791436936559317601 : Int) * (74622806467180178730721 : Int) * (2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881 : Int) = (172675001953858853423953141776421952138572063094966832974717353448163085681374010977526915792100948103592709092267044809700113274094720321 : Int) * 701823600325970477242585032786701002223577304728937519947087158704895281802190071843968921468713306850916214004648122634849 * 3708904011079675697196769 := rfl
  have hBridge15 : (q11EdgeS001G004082F02LogP5 * (q11EdgeS001G004082F02LogY ^ 2)) = N3.frac (172675001953858853423953141776421952138572063094966832974717353448163085681374010977526915792100948103592709092267044809700113274094720321) (2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172675001953858853423953141776421952138572063094966832974717353448163085681374010977526915792100948103592709092267044809700113274094720321 : Int) * 2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881 = (172675001953858853423953141776421952138572063094966832974717353448163085681374010977526915792100948103592709092267044809700113274094720321 : Int) * 2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881 := rfl
  have hBridge19 : (q11EdgeS001G004082F02LogP5 * (q11EdgeS001G004082F02LogY ^ 2)) = q11EdgeS001G004082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02LogY ^ 2) 5 q11EdgeS001G004082F02LogP5 q11EdgeS001G004082F02LogP6 q11EdgeS001G004082F02LogP5_exact hBridge19
def q11EdgeS001G004082F02LogPositive : QI := ⟨((3496579662389 : Rat) / 1099511627776), ((1748289831217 : Rat) / 549755813888)⟩
theorem q11EdgeS001G004082F02LogPositive_exact : logPos q11EdgeS001G004082F02LogArgument q11EdgeS001G004082F02LogK = q11EdgeS001G004082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082F02LogArgument q11EdgeS001G004082F02LogK q11EdgeS001G004082F02LogDown q11EdgeS001G004082F02LogUp q11EdgeS001G004082F02LogY q11EdgeS001G004082F02LogH0 q11EdgeS001G004082F02LogP6 q11EdgeS001G004082F02LogPositive
    q11EdgeS001G004082F02LogDown_exact q11EdgeS001G004082F02LogUp_exact q11EdgeS001G004082F02LogY_exact q11EdgeS001G004082F02LogH0_exact q11EdgeS001G004082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F02LogDown = N3.frac (826339875087) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082F02LogUp = N3.frac (51646242193) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G004082F02LogY = N3.frac (-273171752689) (1925851502863) := rfl
  have hBridge7 : q11EdgeS001G004082F02LogH0 = N3.frac (222575259819315099512104149201417564034536033381698389268305923243838682253053445188929287718928897529745087261015631293580612) (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435) := rfl
  have hBridge8 : q11EdgeS001G004082F02LogP6 = N3.frac (172675001953858853423953141776421952138572063094966832974717353448163085681374010977526915792100948103592709092267044809700113274094720321) (2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826339875087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826339875086 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925851502863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925851502862 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273171752689 : Int) * 1 < (0 : Int) * 1925851502863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273171752688 rfl
  have hBridge16 : q11EdgeS001G004082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082F02LogY) = N3.frac (273171752689) (1925851502863) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273171752689) (1925851502863))
  have hInt18 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273171752689 : Int) * (222575259819315099512104149201417564034536033381698389268305923243838682253053445188929287718928897529745087261015631293580612 : Int) * (425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405 : Int) = (-60801273830051863189283939207660395650663098365804360731991317330359717151442769044249608265464169739970947998478886422693212094549265668 : Int) * 1925851502863 * 221074434102680700331414285327810815700426850989615318783332454992042013767689872630850210262644691658038607411464158629977435 := rfl
  have hBridge22 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0) = N3.frac (-60801273830051863189283939207660395650663098365804360731991317330359717151442769044249608265464169739970947998478886422693212094549265668) (425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-60801273830051863189283939207660395650663098365804360731991317330359717151442769044249608265464169739970947998478886422693212094549265668 : Int) * (425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405 : Int) = (-121602547660103726378567878415320791301326196731608721463982634660719434302885538088499216530928339479941895996957772845386424189098531336 : Int) * 1 * 425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0)) = N3.frac (-121602547660103726378567878415320791301326196731608721463982634660719434302885538088499216530928339479941895996957772845386424189098531336) (425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5012984464023088899477026023885315545199087129733290517882062011431232665481754030573975729361981630061176870781113191364139146842737042960088897215220904548303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273171752689 : Int) * (172675001953858853423953141776421952138572063094966832974717353448163085681374010977526915792100948103592709092267044809700113274094720321 : Int) * (5012984464023088899477026023885315545199087129733290517882062011431232665481754030573975729361981630061176870781113191364139146842737042960088897215220904548303 : Int) = (47169932929312122496741228514073291640908602277382783618027059065818207823091418380464953777600728735077051080536294847100280411566289009888834693169 : Int) * 1925851502863 * 2602996366319371095177726101099428340010340253276894076594334646332623555363148608067278948800238232099460842271772667799180777403492677007489602881 := rfl
  have hBridge32 : ((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) = N3.frac (47169932929312122496741228514073291640908602277382783618027059065818207823091418380464953777600728735077051080536294847100280411566289009888834693169) (5012984464023088899477026023885315545199087129733290517882062011431232665481754030573975729361981630061176870781113191364139146842737042960088897215220904548303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925851502863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273171752689 : Int) * (-273171752689 : Int) * (3708904011079675697196769 : Int) = (74622806467180178730721 : Int) * 1925851502863 * 1925851502863 := rfl
  have hBridge37 : (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) = N3.frac (74622806467180178730721) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082F02LogY ^ 2) = (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogY) := pow_two q11EdgeS001G004082F02LogY
  have hBridge39 : (q11EdgeS001G004082F02LogY ^ 2) = N3.frac (74622806467180178730721) (3708904011079675697196769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3708904011079675697196769 - (74622806467180178730721 : Int) * 1) * (3708904011079675697196769 : Int) = (3634281204612495518466048 : Int) * 1 * 3708904011079675697196769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2)) = N3.frac (3634281204612495518466048) (3708904011079675697196769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5012984464023088899477026023885315545199087129733290517882062011431232665481754030573975729361981630061176870781113191364139146842737042960088897215220904548303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3708904011079675697196769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4912123679175524461662698644132773915129371425417341376989918415290313662277314685765181081325794020408088749936104055259654266836361709384823493487086037630976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3634281204612495518466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (47169932929312122496741228514073291640908602277382783618027059065818207823091418380464953777600728735077051080536294847100280411566289009888834693169 : Int) * 3708904011079675697196769 * (4912123679175524461662698644132773915129371425417341376989918415290313662277314685765181081325794020408088749936104055259654266836361709384823493487086037630976 : Int) = (47169932929312122496741228514073291640908602277382783618027059065818207823091418380464953777600728735077051080536294847100280411566289009888834693169 : Int) * 5012984464023088899477026023885315545199087129733290517882062011431232665481754030573975729361981630061176870781113191364139146842737042960088897215220904548303 * (3634281204612495518466048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2))) = N3.frac (47169932929312122496741228514073291640908602277382783618027059065818207823091418380464953777600728735077051080536294847100280411566289009888834693169) (4912123679175524461662698644132773915129371425417341376989918415290313662277314685765181081325794020408088749936104055259654266836361709384823493487086037630976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4912123679175524461662698644132773915129371425417341376989918415290313662277314685765181081325794020408088749936104055259654266836361709384823493487086037630976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2456061839587762230831349322066386957564685712708670688494959207645156831138657342882590540662897010204044374968052027629827133418180854692411746743543018815488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (47169932929312122496741228514073291640908602277382783618027059065818207823091418380464953777600728735077051080536294847100280411566289009888834693169 : Int) * (2456061839587762230831349322066386957564685712708670688494959207645156831138657342882590540662897010204044374968052027629827133418180854692411746743543018815488 : Int) = (47169932929312122496741228514073291640908602277382783618027059065818207823091418380464953777600728735077051080536294847100280411566289009888834693169 : Int) * 1 * 4912123679175524461662698644132773915129371425417341376989918415290313662277314685765181081325794020408088749936104055259654266836361709384823493487086037630976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2)))) = N3.frac (47169932929312122496741228514073291640908602277382783618027059065818207823091418380464953777600728735077051080536294847100280411566289009888834693169) (2456061839587762230831349322066386957564685712708670688494959207645156831138657342882590540662897010204044374968052027629827133418180854692411746743543018815488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G004082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G004082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G004082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G004082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((51646242193 : Int) * 1099511627776 - (826339875087 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G004082F02LogUp - q11EdgeS001G004082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826339875087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826339875087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826339875087 : Int) = (1 : Int) * 1099511627776 * (826339875087 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082F02LogUp - q11EdgeS001G004082F02LogDown) / q11EdgeS001G004082F02LogDown) = N3.frac (1) (826339875087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2456061839587762230831349322066386957564685712708670688494959207645156831138657342882590540662897010204044374968052027629827133418180854692411746743543018815488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-121602547660103726378567878415320791301326196731608721463982634660719434302885538088499216530928339479941895996957772845386424189098531336 : Int) * 2456061839587762230831349322066386957564685712708670688494959207645156831138657342882590540662897010204044374968052027629827133418180854692411746743543018815488 - (47169932929312122496741228514073291640908602277382783618027059065818207823091418380464953777600728735077051080536294847100280411566289009888834693169 : Int) * 425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405) * (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 : Int) = (-73656308903971204448220401681628641613352400098707222605378611328330191332720584675229700375164521074924404318902995028489013924922729785105476290732251706129433 : Int) * 425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405 * 2456061839587762230831349322066386957564685712708670688494959207645156831138657342882590540662897010204044374968052027629827133418180854692411746743543018815488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2))))) = N3.frac (-73656308903971204448220401681628641613352400098707222605378611328330191332720584675229700375164521074924404318902995028489013924922729785105476290732251706129433) (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-73656308903971204448220401681628641613352400098707222605378611328330191332720584675229700375164521074924404318902995028489013924922729785105476290732251706129433 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240) * (4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000 : Int) = (15642360101249162231506342944185184295384920977856233751648862209585190141222702995360063366197960423563836570979914485728855579788683207758850632344369765379984603961897993483 : Int) * 257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2))))) + ((q11EdgeS001G004082F02LogK : Rat) * L2.lo)) = N3.frac (15642360101249162231506342944185184295384920977856233751648862209585190141222702995360063366197960423563836570979914485728855579788683207758850632344369765379984603961897993483) (4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2456061839587762230831349322066386957564685712708670688494959207645156831138657342882590540662897010204044374968052027629827133418180854692411746743543018815488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-121602547660103726378567878415320791301326196731608721463982634660719434302885538088499216530928339479941895996957772845386424189098531336 : Int) * 2456061839587762230831349322066386957564685712708670688494959207645156831138657342882590540662897010204044374968052027629827133418180854692411746743543018815488 + (47169932929312122496741228514073291640908602277382783618027059065818207823091418380464953777600728735077051080536294847100280411566289009888834693169 : Int) * 425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405) * (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 : Int) = (-73656308894065518533064855957312983625397008854116416127128226768544508928898761032380502515266880781628251284536814301576392007031670898676555598655596420563943 : Int) * 425756531161234885590279543568831550026412966968949220485127641121787418919742478157827929051753825378622891358243900112801874318527896405 * 2456061839587762230831349322066386957564685712708670688494959207645156831138657342882590540662897010204044374968052027629827133418180854692411746743543018815488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2))))) = N3.frac (-73656308894065518533064855957312983625397008854116416127128226768544508928898761032380502515266880781628251284536814301576392007031670898676555598655596420563943) (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826339875087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-73656308894065518533064855957312983625397008854116416127128226768544508928898761032380502515266880781628251284536814301576392007031670898676555598655596420563943 : Int) * 826339875087 + (1 : Int) * 257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240) * (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 : Int) = (-73656308893753435695322620866269220033695515327537825129057278049701916250839462605957113400825517106889445358743691291716019770918437872777790013260711988200423 : Int) * 257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 * 826339875087 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2))))) + ((q11EdgeS001G004082F02LogUp - q11EdgeS001G004082F02LogDown) / q11EdgeS001G004082F02LogDown)) = N3.frac (-73656308893753435695322620866269220033695515327537825129057278049701916250839462605957113400825517106889445358743691291716019770918437872777790013260711988200423) (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-73656308893753435695322620866269220033695515327537825129057278049701916250839462605957113400825517106889445358743691291716019770918437872777790013260711988200423 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240) * (4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000 : Int) = (15642360101444050704143275570549758665785222780782378363561452108224875337018543748024367990959290056762542606479626946573469941568134944720851393805934490619595775055654861557 : Int) * 257886493156715034237291678816970630544291999834410422291970716802741467269559021002672006769604186071424659371645462901131849008908989742703233408072016975626240 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2))))) + ((q11EdgeS001G004082F02LogUp - q11EdgeS001G004082F02LogDown) / q11EdgeS001G004082F02LogDown)) + ((q11EdgeS001G004082F02LogK : Rat) * L2.hi)) = N3.frac (15642360101444050704143275570549758665785222780782378363561452108224875337018543748024367990959290056762542606479626946573469941568134944720851393805934490619595775055654861557) (4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496579662389 : Int) * 4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000 ≤ (15642360101249162231506342944185184295384920977856233751648862209585190141222702995360063366197960423563836570979914485728855579788683207758850632344369765379984603961897993483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2383287429999090997279231457042488601170538413190214756856819888113481190867060685517529866833654129610803347019836216912668656350085334737491252153455564765161496961569783808 rfl
  have hInt115 : (15642360101249162231506342944185184295384920977856233751648862209585190141222702995360063366197960423563836570979914485728855579788683207758850632344369765379984603961897993483 : Int) * 1099511627776 < ((3496579662389 : Int)+1) * 4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2535507071433614581282392665900829394745675572909227196649091305786464397617875475574694383380048760240283448246228673016756564309342112442364731734636800034838503038430216191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2))))) + ((q11EdgeS001G004082F02LogK : Rat) * L2.lo))) = N3.frac (3496579662389) 1099511627776 := root129_rdn_cert (3496579662389 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496579662434 : Int)-1) * 4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000 < (15642360101444050704143275570549758665785222780782378363561452108224875337018543748024367990959290056762542606479626946573469941568134944720851393805934490619595775055654861557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238471150772272610323749267782684837849945176798288883851845098210013029936456459914083353845009725367473758525581783130298163255319951180347869264461876175413824184995807231 rfl
  have hInt119 : (15642360101444050704143275570549758665785222780782378363561452108224875337018543748024367990959290056762542606479626946573469941568134944720851393805934490619595775055654861557 : Int) * 1099511627776 ≤ (3496579662434 : Int) * 4918794501432705578561624122943317995916213986099441953505911193899945588484936161092224250213702889851086795266064889929425220659427447179855983888092364800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4680323350660432968237874855160633158066268809301153069654066095689932558548479701178140896368693164483613036740483106799127057404107495999508114623630488624586175815004192768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2))))) + ((q11EdgeS001G004082F02LogUp - q11EdgeS001G004082F02LogDown) / q11EdgeS001G004082F02LogDown)) + ((q11EdgeS001G004082F02LogK : Rat) * L2.hi))) = N3.frac (3496579662434) 1099511627776 := root129_rup_cert (3496579662434 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082F02LogPositive.lo = N3.frac (3496579662389) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G004082F02LogPositive.hi = N3.frac (1748289831217) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496579662389 : Int) * 1099511627776 = (3496579662389 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2))))) + ((q11EdgeS001G004082F02LogK : Rat) * L2.lo))) = q11EdgeS001G004082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496579662434 : Int) * 549755813888 = (1748289831217 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082F02LogY * q11EdgeS001G004082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082F02LogY) * q11EdgeS001G004082F02LogP6) / ((1 : Rat) - (q11EdgeS001G004082F02LogY ^ 2))))) + ((q11EdgeS001G004082F02LogUp - q11EdgeS001G004082F02LogDown) / q11EdgeS001G004082F02LogDown)) + ((q11EdgeS001G004082F02LogK : Rat) * L2.hi))) = q11EdgeS001G004082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082F02LogValue : QI := ⟨((3496579662389 : Rat) / 1099511627776), ((1748289831217 : Rat) / 549755813888)⟩
theorem q11EdgeS001G004082F02LogValue_exact : logI q11EdgeS001G004082F02LogArgument = q11EdgeS001G004082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082F02LogArgument q11EdgeS001G004082F02LogK q11EdgeS001G004082F02LogPositive q11EdgeS001G004082F02LogValue q11EdgeS001G004082F02LogK_exact q11EdgeS001G004082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F02LogArgument = N3.frac (2354078534371056064098289044617568971305321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (2354078534371056064098289044617568971305321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2354078534371056064098289044617568971305320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082F02LogPositive.lo = N3.frac (3496579662389) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G004082F02LogPositive.hi = N3.frac (1748289831217) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G004082F02LogValue.lo = N3.frac (3496579662389) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G004082F02LogValue.hi = N3.frac (1748289831217) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496579662389 : Int) * 1099511627776 = (3496579662389 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G004082F02LogPositive.lo = q11EdgeS001G004082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748289831217 : Int) * 549755813888 = (1748289831217 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G004082F02LogPositive.hi = q11EdgeS001G004082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082F02AtanMagnitude : Rat := ((1534106087512835962861 : Rat) / 24434537587500000000)
def q11EdgeS001G004082F02AtanReduced : Rat := ((24434537587500000000 : Rat) / 1534106087512835962861)
def q11EdgeS001G004082F02AtanRatio : Rat := ((24434537587500000000 : Rat) / 1534106087512835962861)
def q11EdgeS001G004082F02AtanDown : Rat := ((17512516517 : Rat) / 1099511627776)
def q11EdgeS001G004082F02AtanUp : Rat := ((8756258259 : Rat) / 549755813888)
def q11EdgeS001G004082F02AtanIndex : Nat := 0
theorem q11EdgeS001G004082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082F02AtanArgument = q11EdgeS001G004082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082F02AtanArgument = N3.frac (1534106087512835962861) (24434537587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (0 : Int) * 24434537587500000000 ≤ (1534106087512835962861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534106087512835962861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082F02AtanMagnitude = N3.frac (1534106087512835962861) (24434537587500000000) := rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1534106087512835962861 : Int) * 24434537587500000000 = (1534106087512835962861 : Int) * 24434537587500000000 := rfl
  have hBridge11 : q11EdgeS001G004082F02AtanArgument = q11EdgeS001G004082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082F02AtanMagnitude = q11EdgeS001G004082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G004082F02AtanMagnitude = N3.frac (1534106087512835962861) (24434537587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (1 : Int) * 24434537587500000000 < (1534106087512835962861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1509671549925335962860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24434537587500000000 * (1534106087512835962861 : Int) = (24434537587500000000 : Int) * 1 * (1534106087512835962861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082F02AtanMagnitude) = N3.frac (24434537587500000000) (1534106087512835962861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082F02AtanReduced = N3.frac (24434537587500000000) (1534106087512835962861) := rfl
  have hInt14 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24434537587500000000 : Int) * 1534106087512835962861 = (24434537587500000000 : Int) * 1534106087512835962861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082F02AtanMagnitude) = q11EdgeS001G004082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082F02AtanIndex_exact : atIdx q11EdgeS001G004082F02AtanReduced = q11EdgeS001G004082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G004082F02AtanReduced = N3.frac (24434537587500000000) (1534106087512835962861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1534106087512835962861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1534106087512835962860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24434537587500000000 : Int) * 8 < (1 : Int) * 1534106087512835962861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1338629786812835962860 rfl
  have hBridge13 : q11EdgeS001G004082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082F02AtanIndex]
theorem q11EdgeS001G004082F02AtanRatio_exact : (q11EdgeS001G004082F02AtanReduced - (q11EdgeS001G004082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082F02AtanReduced * ((q11EdgeS001G004082F02AtanIndex : Rat) / 4)) = q11EdgeS001G004082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G004082F02AtanReduced = N3.frac (24434537587500000000) (1534106087512835962861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24434537587500000000 : Int) * 1 - (0 : Int) * 1534106087512835962861) * (1534106087512835962861 : Int) = (24434537587500000000 : Int) * 1534106087512835962861 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082F02AtanReduced - ((q11EdgeS001G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (24434537587500000000) (1534106087512835962861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24434537587500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1534106087512835962861 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082F02AtanReduced * ((q11EdgeS001G004082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082F02AtanReduced * ((q11EdgeS001G004082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24434537587500000000 : Int) * 1 * (1534106087512835962861 : Int) = (24434537587500000000 : Int) * 1534106087512835962861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082F02AtanReduced - ((q11EdgeS001G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082F02AtanReduced * ((q11EdgeS001G004082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24434537587500000000) (1534106087512835962861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082F02AtanRatio = N3.frac (24434537587500000000) (1534106087512835962861) := rfl
  have hInt35 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1534106087512835962861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24434537587500000000 : Int) * 1534106087512835962861 = (24434537587500000000 : Int) * 1534106087512835962861 := rfl
  have hBridge38 : ((q11EdgeS001G004082F02AtanReduced - ((q11EdgeS001G004082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082F02AtanReduced * ((q11EdgeS001G004082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082F02AtanDown_exact : rdn q11EdgeS001G004082F02AtanRatio = q11EdgeS001G004082F02AtanDown := by
  have hBridge1 : q11EdgeS001G004082F02AtanRatio = N3.frac (24434537587500000000) (1534106087512835962861) := rfl
  have hInt2 : 0 < (1534106087512835962861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17512516517 : Int) * 1534106087512835962861 ≤ (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387193781285138924863 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 < ((17512516517 : Int)+1) * 1534106087512835962861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1146912306227697037997 rfl
  have hBridge5 : (rdn q11EdgeS001G004082F02AtanRatio) = N3.frac (17512516517) 1099511627776 := root129_rdn_cert (17512516517 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17512516517 : Int) * 1099511627776 = (17512516517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082F02AtanRatio) = q11EdgeS001G004082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082F02AtanUp_exact : rup q11EdgeS001G004082F02AtanRatio = q11EdgeS001G004082F02AtanUp := by
  have hBridge1 : q11EdgeS001G004082F02AtanRatio = N3.frac (24434537587500000000) (1534106087512835962861) := rfl
  have hInt2 : 0 < (1534106087512835962861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17512516518 : Int)-1) * 1534106087512835962861 < (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387193781285138924862 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 ≤ (17512516518 : Int) * 1534106087512835962861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1146912306227697037998 rfl
  have hBridge5 : (rup q11EdgeS001G004082F02AtanRatio) = N3.frac (17512516518) 1099511627776 := root129_rup_cert (17512516518 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082F02AtanUp = N3.frac (8756258259) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17512516518 : Int) * 549755813888 = (8756258259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082F02AtanRatio) = q11EdgeS001G004082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082F02AtanH0 : Rat := ((8946739322898834339994239898169943222558887515276298753147448293759449103205335429847347785723480687161276917867985847254493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G004082F02AtanH1 : Rat := ((2466689577773904833018376033295787492066021063372777410985269348744875024389774475747236823741423323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G004082F02AtanH2 : Rat := ((1224203188108364046588300996795107753170186004331645875760705294967294096813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G004082F02AtanH3 : Rat := ((144660119245323825472300228595704782187729786563919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G004082F02AtanH4 : Rat := ((13295423821648097141466335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G004082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082F02AtanP1 : Rat := ((306688234758197811289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G004082F02AtanP2 : Rat := ((94057673339099452108641268295430055841521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G004082F02AtanP3 : Rat := ((28846381801831616178207699608116519561813555543942271248730569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G004082F02AtanP4 : Rat := ((8846845913964739876815920195654348272360581338483955724130214871780216335467593441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G004082F02AtanP5 : Rat := ((2713223556531621219869150682812216712766837211192531842605880080545122983079545593252726723354292155449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G004082F02AtanP6 : Rat := ((832113743057042239178627103015151183943309141076284981706701616564378040304392995291403124259036865353172199831293955063761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G004082F02AtanH6_exact : hsum (-q11EdgeS001G004082F02AtanDown ^ 2) 6 0 = q11EdgeS001G004082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge8 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (-306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082F02AtanH5_exact : hsum (-q11EdgeS001G004082F02AtanDown ^ 2) 5 1 = q11EdgeS001G004082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge8 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (-306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-306688234758197811289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH6)) = q11EdgeS001G004082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F02AtanDown ^ 2) 5 0 q11EdgeS001G004082F02AtanH6 q11EdgeS001G004082F02AtanH5 q11EdgeS001G004082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_55d5a0f6e39b8b3a : q11EdgeS001G004082F02AtanH4 = N3.frac (13295423821648097141466335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanH4_exact : hsum (-q11EdgeS001G004082F02AtanDown ^ 2) 4 2 = q11EdgeS001G004082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge8 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (-306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F02AtanH4 = N3.frac (13295423821648097141466335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55d5a0f6e39b8b3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-306688234758197811289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-306688234758197811289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH5) = N3.frac (-306688234758197811289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-306688234758197811289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295423821648097141466335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH5)) = N3.frac (13295423821648097141466335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295423821648097141466335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295423821648097141466335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH5)) = q11EdgeS001G004082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F02AtanDown ^ 2) 4 1 q11EdgeS001G004082F02AtanH5 q11EdgeS001G004082F02AtanH4 q11EdgeS001G004082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fac965b85acf4f4f : q11EdgeS001G004082F02AtanH3 = N3.frac (144660119245323825472300228595704782187729786563919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanH3_exact : hsum (-q11EdgeS001G004082F02AtanDown ^ 2) 3 3 = q11EdgeS001G004082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge8 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (-306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F02AtanH3 = N3.frac (144660119245323825472300228595704782187729786563919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fac965b85acf4f4f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F02AtanH4 = N3.frac (13295423821648097141466335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55d5a0f6e39b8b3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-306688234758197811289 : Int) * (13295423821648097141466335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4077550062223347123509977601033822601076455815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH4) = N3.frac (-4077550062223347123509977601033822601076455815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4077550062223347123509977601033822601076455815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144660119245323825472300228595704782187729786563919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH4)) = N3.frac (144660119245323825472300228595704782187729786563919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144660119245323825472300228595704782187729786563919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144660119245323825472300228595704782187729786563919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH4)) = q11EdgeS001G004082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F02AtanDown ^ 2) 3 2 q11EdgeS001G004082F02AtanH4 q11EdgeS001G004082F02AtanH3 q11EdgeS001G004082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a433d17ed8df926f : q11EdgeS001G004082F02AtanH2 = N3.frac (1224203188108364046588300996795107753170186004331645875760705294967294096813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanH2_exact : hsum (-q11EdgeS001G004082F02AtanDown ^ 2) 2 4 = q11EdgeS001G004082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge8 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (-306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F02AtanH2 = N3.frac (1224203188108364046588300996795107753170186004331645875760705294967294096813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a433d17ed8df926f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F02AtanH3 = N3.frac (144660119245323825472300228595704782187729786563919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fac965b85acf4f4f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-306688234758197811289 : Int) * (144660119245323825472300228595704782187729786563919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-44365556611258762584834243946955659652067240631612443513560505698281591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH3) = N3.frac (-44365556611258762584834243946955659652067240631612443513560505698281591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-44365556611258762584834243946955659652067240631612443513560505698281591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224203188108364046588300996795107753170186004331645875760705294967294096813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH3)) = N3.frac (1224203188108364046588300996795107753170186004331645875760705294967294096813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224203188108364046588300996795107753170186004331645875760705294967294096813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224203188108364046588300996795107753170186004331645875760705294967294096813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH3)) = q11EdgeS001G004082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F02AtanDown ^ 2) 2 3 q11EdgeS001G004082F02AtanH3 q11EdgeS001G004082F02AtanH2 q11EdgeS001G004082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce797a6232ce1e69 : q11EdgeS001G004082F02AtanH1 = N3.frac (2466689577773904833018376033295787492066021063372777410985269348744875024389774475747236823741423323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanH1_exact : hsum (-q11EdgeS001G004082F02AtanDown ^ 2) 1 5 = q11EdgeS001G004082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge8 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (-306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F02AtanH1 = N3.frac (2466689577773904833018376033295787492066021063372777410985269348744875024389774475747236823741423323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce797a6232ce1e69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F02AtanH2 = N3.frac (1224203188108364046588300996795107753170186004331645875760705294967294096813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a433d17ed8df926f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-306688234758197811289 : Int) * (1224203188108364046588300996795107753170186004331645875760705294967294096813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-375448714746312147874037330045200300102659949156538303563708289788758886865359529284386670321957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH2) = N3.frac (-375448714746312147874037330045200300102659949156538303563708289788758886865359529284386670321957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-375448714746312147874037330045200300102659949156538303563708289788758886865359529284386670321957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466689577773904833018376033295787492066021063372777410985269348744875024389774475747236823741423323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH2)) = N3.frac (2466689577773904833018376033295787492066021063372777410985269348744875024389774475747236823741423323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466689577773904833018376033295787492066021063372777410985269348744875024389774475747236823741423323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466689577773904833018376033295787492066021063372777410985269348744875024389774475747236823741423323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH2)) = q11EdgeS001G004082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F02AtanDown ^ 2) 1 4 q11EdgeS001G004082F02AtanH2 q11EdgeS001G004082F02AtanH1 q11EdgeS001G004082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3d3fe4933b8b5c0e : q11EdgeS001G004082F02AtanH0 = N3.frac (8946739322898834339994239898169943222558887515276298753147448293759449103205335429847347785723480687161276917867985847254493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanH0_exact : hsum (-q11EdgeS001G004082F02AtanDown ^ 2) 0 6 = q11EdgeS001G004082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge8 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (-306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F02AtanH0 = N3.frac (8946739322898834339994239898169943222558887515276298753147448293759449103205335429847347785723480687161276917867985847254493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d3fe4933b8b5c0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F02AtanH1 = N3.frac (2466689577773904833018376033295787492066021063372777410985269348744875024389774475747236823741423323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce797a6232ce1e69
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-306688234758197811289 : Int) * (2466689577773904833018376033295787492066021063372777410985269348744875024389774475747236823741423323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-756504672303923163520032820492921993543056876960718810786376653894907083019309544373363392196898764127573017584217293347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH1) = N3.frac (-756504672303923163520032820492921993543056876960718810786376653894907083019309544373363392196898764127573017584217293347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-756504672303923163520032820492921993543056876960718810786376653894907083019309544373363392196898764127573017584217293347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946739322898834339994239898169943222558887515276298753147448293759449103205335429847347785723480687161276917867985847254493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH1)) = N3.frac (8946739322898834339994239898169943222558887515276298753147448293759449103205335429847347785723480687161276917867985847254493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946739322898834339994239898169943222558887515276298753147448293759449103205335429847347785723480687161276917867985847254493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946739322898834339994239898169943222558887515276298753147448293759449103205335429847347785723480687161276917867985847254493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082F02AtanDown ^ 2)) * q11EdgeS001G004082F02AtanH1)) = q11EdgeS001G004082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F02AtanDown ^ 2) 0 5 q11EdgeS001G004082F02AtanH1 q11EdgeS001G004082F02AtanH0 q11EdgeS001G004082F02AtanH1_exact hBridge33
theorem q11EdgeS001G004082F02AtanP0_exact : (q11EdgeS001G004082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G004082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aaf084de561cd82a : q11EdgeS001G004082F02AtanP1 = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanP1_exact : (q11EdgeS001G004082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G004082F02AtanP1 = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aaf084de561cd82a
  have hBridge2 : q11EdgeS001G004082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge10 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (306688234758197811289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F02AtanP0 * (q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306688234758197811289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (306688234758197811289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F02AtanP0 * (q11EdgeS001G004082F02AtanDown ^ 2)) = q11EdgeS001G004082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02AtanDown ^ 2) 0 q11EdgeS001G004082F02AtanP0 q11EdgeS001G004082F02AtanP1 q11EdgeS001G004082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9c5c4581b522872d : q11EdgeS001G004082F02AtanP2 = N3.frac (94057673339099452108641268295430055841521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanP2_exact : (q11EdgeS001G004082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G004082F02AtanP2 = N3.frac (94057673339099452108641268295430055841521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c5c4581b522872d
  have hBridge2 : q11EdgeS001G004082F02AtanP1 = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aaf084de561cd82a
  have hBridge3 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge10 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306688234758197811289 : Int) * (306688234758197811289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (94057673339099452108641268295430055841521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F02AtanP1 * (q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (94057673339099452108641268295430055841521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94057673339099452108641268295430055841521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (94057673339099452108641268295430055841521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F02AtanP1 * (q11EdgeS001G004082F02AtanDown ^ 2)) = q11EdgeS001G004082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02AtanDown ^ 2) 1 q11EdgeS001G004082F02AtanP1 q11EdgeS001G004082F02AtanP2 q11EdgeS001G004082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b75761b26c831cd : q11EdgeS001G004082F02AtanP3 = N3.frac (28846381801831616178207699608116519561813555543942271248730569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanP3_exact : (q11EdgeS001G004082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G004082F02AtanP3 = N3.frac (28846381801831616178207699608116519561813555543942271248730569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b75761b26c831cd
  have hBridge2 : q11EdgeS001G004082F02AtanP2 = N3.frac (94057673339099452108641268295430055841521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c5c4581b522872d
  have hBridge3 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge10 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94057673339099452108641268295430055841521 : Int) * (306688234758197811289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28846381801831616178207699608116519561813555543942271248730569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F02AtanP2 * (q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (28846381801831616178207699608116519561813555543942271248730569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28846381801831616178207699608116519561813555543942271248730569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28846381801831616178207699608116519561813555543942271248730569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F02AtanP2 * (q11EdgeS001G004082F02AtanDown ^ 2)) = q11EdgeS001G004082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02AtanDown ^ 2) 2 q11EdgeS001G004082F02AtanP2 q11EdgeS001G004082F02AtanP3 q11EdgeS001G004082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_287c8777980d58dd : q11EdgeS001G004082F02AtanP4 = N3.frac (8846845913964739876815920195654348272360581338483955724130214871780216335467593441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanP4_exact : (q11EdgeS001G004082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G004082F02AtanP4 = N3.frac (8846845913964739876815920195654348272360581338483955724130214871780216335467593441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_287c8777980d58dd
  have hBridge2 : q11EdgeS001G004082F02AtanP3 = N3.frac (28846381801831616178207699608116519561813555543942271248730569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b75761b26c831cd
  have hBridge3 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge10 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28846381801831616178207699608116519561813555543942271248730569 : Int) * (306688234758197811289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8846845913964739876815920195654348272360581338483955724130214871780216335467593441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F02AtanP3 * (q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (8846845913964739876815920195654348272360581338483955724130214871780216335467593441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8846845913964739876815920195654348272360581338483955724130214871780216335467593441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8846845913964739876815920195654348272360581338483955724130214871780216335467593441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F02AtanP3 * (q11EdgeS001G004082F02AtanDown ^ 2)) = q11EdgeS001G004082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02AtanDown ^ 2) 3 q11EdgeS001G004082F02AtanP3 q11EdgeS001G004082F02AtanP4 q11EdgeS001G004082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_290f03d0981e7ba3 : q11EdgeS001G004082F02AtanP5 = N3.frac (2713223556531621219869150682812216712766837211192531842605880080545122983079545593252726723354292155449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanP5_exact : (q11EdgeS001G004082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G004082F02AtanP5 = N3.frac (2713223556531621219869150682812216712766837211192531842605880080545122983079545593252726723354292155449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_290f03d0981e7ba3
  have hBridge2 : q11EdgeS001G004082F02AtanP4 = N3.frac (8846845913964739876815920195654348272360581338483955724130214871780216335467593441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_287c8777980d58dd
  have hBridge3 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge10 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8846845913964739876815920195654348272360581338483955724130214871780216335467593441 : Int) * (306688234758197811289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2713223556531621219869150682812216712766837211192531842605880080545122983079545593252726723354292155449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F02AtanP4 * (q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (2713223556531621219869150682812216712766837211192531842605880080545122983079545593252726723354292155449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2713223556531621219869150682812216712766837211192531842605880080545122983079545593252726723354292155449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2713223556531621219869150682812216712766837211192531842605880080545122983079545593252726723354292155449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F02AtanP4 * (q11EdgeS001G004082F02AtanDown ^ 2)) = q11EdgeS001G004082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02AtanDown ^ 2) 4 q11EdgeS001G004082F02AtanP4 q11EdgeS001G004082F02AtanP5 q11EdgeS001G004082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_008c3acd33272b3f : q11EdgeS001G004082F02AtanP6 = N3.frac (832113743057042239178627103015151183943309141076284981706701616564378040304392995291403124259036865353172199831293955063761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanP6_exact : (q11EdgeS001G004082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G004082F02AtanP6 = N3.frac (832113743057042239178627103015151183943309141076284981706701616564378040304392995291403124259036865353172199831293955063761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_008c3acd33272b3f
  have hBridge2 : q11EdgeS001G004082F02AtanP5 = N3.frac (2713223556531621219869150682812216712766837211192531842605880080545122983079545593252726723354292155449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_290f03d0981e7ba3
  have hBridge3 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17512516517 : Int) * (17512516517 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (306688234758197811289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F02AtanDown ^ 2) = (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanDown) := pow_two q11EdgeS001G004082F02AtanDown
  have hBridge10 : (q11EdgeS001G004082F02AtanDown ^ 2) = N3.frac (306688234758197811289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2713223556531621219869150682812216712766837211192531842605880080545122983079545593252726723354292155449 : Int) * (306688234758197811289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (832113743057042239178627103015151183943309141076284981706701616564378040304392995291403124259036865353172199831293955063761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F02AtanP5 * (q11EdgeS001G004082F02AtanDown ^ 2)) = N3.frac (832113743057042239178627103015151183943309141076284981706701616564378040304392995291403124259036865353172199831293955063761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (832113743057042239178627103015151183943309141076284981706701616564378040304392995291403124259036865353172199831293955063761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (832113743057042239178627103015151183943309141076284981706701616564378040304392995291403124259036865353172199831293955063761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F02AtanP5 * (q11EdgeS001G004082F02AtanDown ^ 2)) = q11EdgeS001G004082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F02AtanDown ^ 2) 5 q11EdgeS001G004082F02AtanP5 q11EdgeS001G004082F02AtanP6 q11EdgeS001G004082F02AtanP5_exact hBridge19
def q11EdgeS001G004082F02AtanSeries : QI := ⟨((2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523 : Rat) / (45045 * 2 ^ 520)), ((2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082F02AtanShifted : QI := ⟨((2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523 : Rat) / (45045 * 2 ^ 520)), ((2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082F02AtanPositive : QI := ⟨((4585308286871688412320647359309867203576842719558934608533560297838049420934283505397003287714751441107715696039050994713547749184620382394341412038273255506441792143450686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4585308286874370510026910842039499212055545262470742006534595523119231807768282756003944365267513942702377942800219348352485265146723094551724178527901539383960894101934062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G004082F02AtanValue : QI := ⟨((427399447583 : Rat) / 274877906944), ((854798895167 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3c349dddd2431157 : q11EdgeS001G004082F02AtanSeries.lo = N3.frac (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20bdb83588ad50c8 : q11EdgeS001G004082F02AtanSeries.hi = N3.frac (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanSeries_exact : atser q11EdgeS001G004082F02AtanRatio = q11EdgeS001G004082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082F02AtanRatio q11EdgeS001G004082F02AtanDown q11EdgeS001G004082F02AtanUp q11EdgeS001G004082F02AtanH0 q11EdgeS001G004082F02AtanP6 q11EdgeS001G004082F02AtanSeries
    q11EdgeS001G004082F02AtanDown_exact q11EdgeS001G004082F02AtanUp_exact q11EdgeS001G004082F02AtanH0_exact q11EdgeS001G004082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F02AtanDown = N3.frac (17512516517) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082F02AtanUp = N3.frac (8756258259) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082F02AtanH0 = N3.frac (8946739322898834339994239898169943222558887515276298753147448293759449103205335429847347785723480687161276917867985847254493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d3fe4933b8b5c0e
  have hBridge7 : q11EdgeS001G004082F02AtanP6 = N3.frac (832113743057042239178627103015151183943309141076284981706701616564378040304392995291403124259036865353172199831293955063761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_008c3acd33272b3f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (17512516517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17512516517 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17512516517 : Int) * (8946739322898834339994239898169943222558887515276298753147448293759449103205335429847347785723480687161276917867985847254493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (156679920165559232699195919901561528758014724616421271733121193980865820444704274357726972886125832328642371866973954575566547764960881 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanH0) = N3.frac (156679920165559232699195919901561528758014724616421271733121193980865820444704274357726972886125832328642371866973954575566547764960881) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17512516517 : Int) * (832113743057042239178627103015151183943309141076284981706701616564378040304392995291403124259036865353172199831293955063761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14572405669309146286782371654936695610059306524735523899137654909674271224662774037699800441691786491009333187890760001536370300640437 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanP6) = N3.frac (14572405669309146286782371654936695610059306524735523899137654909674271224662774037699800441691786491009333187890760001536370300640437) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14572405669309146286782371654936695610059306524735523899137654909674271224662774037699800441691786491009333187890760001536370300640437 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14572405669309146286782371654936695610059306524735523899137654909674271224662774037699800441691786491009333187890760001536370300640437 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanP6) / (13 : Rat)) = N3.frac (14572405669309146286782371654936695610059306524735523899137654909674271224662774037699800441691786491009333187890760001536370300640437) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((156679920165559232699195919901561528758014724616421271733121193980865820444704274357726972886125832328642371866973954575566547764960881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14572405669309146286782371654936695610059306524735523899137654909674271224662774037699800441691786491009333187890760001536370300640437 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanH0) - ((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanP6) / (13 : Rat))) = N3.frac (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((156679920165559232699195919901561528758014724616421271733121193980865820444704274357726972886125832328642371866973954575566547764960881 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14572405669309146286782371654936695610059306524735523899137654909674271224662774037699800441691786491009333187890760001536370300640437 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2462387211742943693107615377478130833626764671560921816416722640948685845138089283123673588856091250764236714642156867492989104520089858195071883778638737427933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanH0) + ((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanP6) / (13 : Rat))) = N3.frac (2462387211742943693107615377478130833626764671560921816416722640948685845138089283123673588856091250764236714642156867492989104520089858195071883778638737427933) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8756258259 : Int) * 1099511627776 - (17512516517 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G004082F02AtanUp - q11EdgeS001G004082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2462387211742943693107615377478130833626764671560921816416722640948685845138089283123673588856091250764236714642156867492989104520089858195071883778638737427933 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanH0) + ((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G004082F02AtanUp - q11EdgeS001G004082F02AtanDown)) = N3.frac (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082F02AtanSeries.lo = N3.frac (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c349dddd2431157
  have hBridge52 : q11EdgeS001G004082F02AtanSeries.hi = N3.frac (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20bdb83588ad50c8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanH0) - ((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanP6) / (13 : Rat))) = q11EdgeS001G004082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanH0) + ((q11EdgeS001G004082F02AtanDown * q11EdgeS001G004082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G004082F02AtanUp - q11EdgeS001G004082F02AtanDown)) = q11EdgeS001G004082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c063544455785bcc : q11EdgeS001G004082F02AtanShifted.lo = N3.frac (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a433dc7e3661d0a7 : q11EdgeS001G004082F02AtanShifted.hi = N3.frac (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanShifted_exact : atanS q11EdgeS001G004082F02AtanReduced = q11EdgeS001G004082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082F02AtanReduced q11EdgeS001G004082F02AtanRatio q11EdgeS001G004082F02AtanIndex q11EdgeS001G004082F02AtanSeries q11EdgeS001G004082F02AtanShifted
    q11EdgeS001G004082F02AtanIndex_exact q11EdgeS001G004082F02AtanRatio_exact q11EdgeS001G004082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F02AtanSeries.lo = N3.frac (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c349dddd2431157
  have hBridge5 : q11EdgeS001G004082F02AtanSeries.hi = N3.frac (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20bdb83588ad50c8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082F02AtanSeries.lo) = N3.frac (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082F02AtanSeries.hi) = N3.frac (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082F02AtanShifted.lo = N3.frac (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c063544455785bcc
  have hBridge17 : q11EdgeS001G004082F02AtanShifted.hi = N3.frac (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a433dc7e3661d0a7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082F02AtanSeries.lo) = q11EdgeS001G004082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082F02AtanSeries.hi) = q11EdgeS001G004082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_94f260552a5fa9ca : q11EdgeS001G004082F02AtanPositive.lo = N3.frac (4585308286871688412320647359309867203576842719558934608533560297838049420934283505397003287714751441107715696039050994713547749184620382394341412038273255506441792143450686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e90ad148a89ff9ee : q11EdgeS001G004082F02AtanPositive.hi = N3.frac (4585308286874370510026910842039499212055545262470742006534595523119231807768282756003944365267513942702377942800219348352485265146723094551724178527901539383960894101934062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F02AtanPositive_exact : atanP q11EdgeS001G004082F02AtanMagnitude = q11EdgeS001G004082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082F02AtanMagnitude q11EdgeS001G004082F02AtanReduced q11EdgeS001G004082F02AtanShifted q11EdgeS001G004082F02AtanPositive
    q11EdgeS001G004082F02AtanReduced_exact q11EdgeS001G004082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F02AtanMagnitude = N3.frac (1534106087512835962861) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (1 : Int) * 24434537587500000000 < (1534106087512835962861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1509671549925335962860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082F02AtanShifted.lo = N3.frac (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c063544455785bcc
  have hBridge24 : q11EdgeS001G004082F02AtanShifted.hi = N3.frac (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a433dc7e3661d0a7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2462387211883562856556599247540714880842797847803367419753066266439136570384414153098809931214410439176731710483051271605352865848415312259545424590260578405853 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4585308286871688412320647359309867203576842719558934608533560297838049420934283505397003287714751441107715696039050994713547749184620382394341412038273255506441792143450686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082F02AtanShifted.hi) = N3.frac (4585308286871688412320647359309867203576842719558934608533560297838049420934283505397003287714751441107715696039050994713547749184620382394341412038273255506441792143450686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2462387211742943693107514390706842521242997269725353105116144929954469427957468259175149546156504337740155455025095943412606409841097775228261236732455299199523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4585308286874370510026910842039499212055545262470742006534595523119231807768282756003944365267513942702377942800219348352485265146723094551724178527901539383960894101934062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082F02AtanShifted.lo) = N3.frac (4585308286874370510026910842039499212055545262470742006534595523119231807768282756003944365267513942702377942800219348352485265146723094551724178527901539383960894101934062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082F02AtanPositive.lo = N3.frac (4585308286871688412320647359309867203576842719558934608533560297838049420934283505397003287714751441107715696039050994713547749184620382394341412038273255506441792143450686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94f260552a5fa9ca
  have hBridge46 : q11EdgeS001G004082F02AtanPositive.hi = N3.frac (4585308286874370510026910842039499212055545262470742006534595523119231807768282756003944365267513942702377942800219348352485265146723094551724178527901539383960894101934062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e90ad148a89ff9ee
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4585308286871688412320647359309867203576842719558934608533560297838049420934283505397003287714751441107715696039050994713547749184620382394341412038273255506441792143450686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4585308286871688412320647359309867203576842719558934608533560297838049420934283505397003287714751441107715696039050994713547749184620382394341412038273255506441792143450686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082F02AtanShifted.hi) = q11EdgeS001G004082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4585308286874370510026910842039499212055545262470742006534595523119231807768282756003944365267513942702377942800219348352485265146723094551724178527901539383960894101934062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4585308286874370510026910842039499212055545262470742006534595523119231807768282756003944365267513942702377942800219348352485265146723094551724178527901539383960894101934062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082F02AtanShifted.lo) = q11EdgeS001G004082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082F02AtanValue_exact : atanI q11EdgeS001G004082F02AtanArgument = q11EdgeS001G004082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082F02AtanArgument q11EdgeS001G004082F02AtanMagnitude q11EdgeS001G004082F02AtanPositive q11EdgeS001G004082F02AtanValue
    q11EdgeS001G004082F02AtanMagnitude_exact q11EdgeS001G004082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F02AtanArgument = N3.frac (1534106087512835962861) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (0 : Int) * 24434537587500000000 ≤ (1534106087512835962861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534106087512835962861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082F02AtanPositive.lo = N3.frac (4585308286871688412320647359309867203576842719558934608533560297838049420934283505397003287714751441107715696039050994713547749184620382394341412038273255506441792143450686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94f260552a5fa9ca
  have hBridge10 : q11EdgeS001G004082F02AtanPositive.hi = N3.frac (4585308286874370510026910842039499212055545262470742006534595523119231807768282756003944365267513942702377942800219348352485265146723094551724178527901539383960894101934062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e90ad148a89ff9ee
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709597790332 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4585308286871688412320647359309867203576842719558934608533560297838049420934283505397003287714751441107715696039050994713547749184620382394341412038273255506441792143450686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 444872254779820106764334848300535590469588529310943054610958741018988963110955167402143817612156919113456462651149298194793785935283039613461081918179784640112748749737951232 rfl
  have hInt13 : (4585308286871688412320647359309867203576842719558934608533560297838049420934283505397003287714751441107715696039050994713547749184620382394341412038273255506441792143450686807 : Int) * 1099511627776 < ((1709597790332 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2504125343873814103930547749571448485762384289969254014234538452498817974070016139092194208564250136063777351079369569777410040486905110988282588587089053759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G004082F02AtanPositive.lo) = N3.frac (1709597790332) 1099511627776 := root129_rdn_cert (1709597790332 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709597790334 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4585308286874370510026910842039499212055545262470742006534595523119231807768282756003944365267513942702377942800219348352485265146723094551724178527901539383960894101934062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 444872270994223702874005602319017899709458696348075067793174997292609160731924005065158445316632553241823066046831580868125731381405167913017238753355753145878453218101428223 rfl
  have hInt17 : (4585308286874370510026910842039499212055545262470742006534595523119231807768282756003944365267513942702377942800219348352485265146723094551724178527901539383960894101934062249 : Int) * 1099511627776 ≤ (1709597790334 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2504125327659410507820876995552966176522514122932122001052322196225197776449047301429179580859774501935410747683687287104078095040782982688726431751913085254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G004082F02AtanPositive.hi) = N3.frac (1709597790334) 1099511627776 := root129_rup_cert (1709597790334 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082F02AtanValue.lo = N3.frac (427399447583) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G004082F02AtanValue.hi = N3.frac (854798895167) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709597790332 : Int) * 274877906944 = (427399447583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082F02AtanPositive.lo) = q11EdgeS001G004082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709597790334 : Int) * 549755813888 = (854798895167 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082F02AtanPositive.hi) = q11EdgeS001G004082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082F02 : EV := ⟨⟨((3314752576965 : Rat) / 1099511627776), ((828688144269 : Rat) / 274877906944)⟩, ⟨((3496579662389 : Rat) / 2199023255552), ((1748289831217 : Rat) / 1099511627776)⟩, ⟨((427399447583 : Rat) / 274877906944), ((854798895167 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G004082F02AtU_exact : edge q11EdgeS001G004082F02U q11EdgeS001G004082Y = q11EdgeS001G004082F02 := by
  refine q11Edge082_exact q11EdgeS001G004082F02U q11EdgeS001G004082Y q11EdgeS001G004082F02LogArgument q11EdgeS001G004082F02AtanArgument q11EdgeS001G004082F02LogValue q11EdgeS001G004082F02AtanValue q11EdgeS001G004082F02
    q11EdgeS001G004082F02LogArgument_exact q11EdgeS001G004082F02AtanArgument_exact q11EdgeS001G004082F02LogValue_exact q11EdgeS001G004082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F02U = N3.frac (1534106087512835962861) (312864323564914445000) := rfl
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
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (1534106087512835962861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1534106087512835962861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082F02LogValue.lo = N3.frac (3496579662389) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G004082F02LogValue.hi = N3.frac (1748289831217) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496579662389 : Int) * (2199023255552 : Int) = (3496579662389 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.lo) = N3.frac (3496579662389) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1748289831217 : Int) * (1099511627776 : Int) = (1748289831217 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.hi) = N3.frac (1748289831217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082F02AtanValue.lo = N3.frac (427399447583) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G004082F02AtanValue.hi = N3.frac (854798895167) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496579662389 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297556406837 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297556406837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1534106087512835962861 : Int) * (1297556406837 : Int) * (687995923351792473248251248640000 : Int) = (1990589182619923706085712338480657 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.lo) - (1 : Rat))) = N3.frac (1990589182619923706085712338480657) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537496815118587869725196288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (427399447583 : Int) * (537496815118587869725196288 : Int) = (65270674167772184537578125 : Int) * 62572864712982889 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082F02AtanValue.lo) = N3.frac (65270674167772184537578125) (537496815118587869725196288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537496815118587869725196288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1990589182619923706085712338480657 : Int) * 537496815118587869725196288 + (65270674167772184537578125 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (2074135645554672102293812338480657 : Int) * 687995923351792473248251248640000 * 537496815118587869725196288 := rfl
  have hBridge57 : ((q11EdgeS001G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F02AtanValue.lo)) = N3.frac (2074135645554672102293812338480657) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1748289831217 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648778203441 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.hi) - (1 : Rat)) = N3.frac (648778203441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343997961675896236624125624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1534106087512835962861 : Int) * (648778203441 : Int) * (343997961675896236624125624320000 : Int) = (995294591344479240011894978404701 : Int) * 312864323564914445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.hi) - (1 : Rat))) = N3.frac (995294591344479240011894978404701) (343997961675896236624125624320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (854798895167 : Int) * (1074993630237175739450392576 : Int) = (130541348335697084935078125 : Int) * 62572864712982889 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082F02AtanValue.hi) = N3.frac (130541348335697084935078125) (1074993630237175739450392576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343997961675896236624125624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343997961675896236624125624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((995294591344479240011894978404701 : Int) * 1074993630237175739450392576 + (130541348335697084935078125 : Int) * 343997961675896236624125624320000) * (343997961675896236624125624320000 : Int) = (1037067822811902307191119978404701 : Int) * 343997961675896236624125624320000 * 1074993630237175739450392576 := rfl
  have hBridge77 : ((q11EdgeS001G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F02AtanValue.hi)) = N3.frac (1037067822811902307191119978404701) (343997961675896236624125624320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3314752576965 : Int) * 687995923351792473248251248640000 ≤ (2074135645554672102293812338480657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273380643473937086321309182328832 rfl
  have hInt80 : (2074135645554672102293812338480657 : Int) * 1099511627776 < ((3314752576965 : Int)+1) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414615279877855386926942066311167 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F02AtanValue.lo))) = N3.frac (3314752576965) 1099511627776 := root129_rdn_cert (3314752576965 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343997961675896236624125624320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3314752577076 : Int)-1) * 343997961675896236624125624320000 < (1037067822811902307191119978404701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302914986683906455003469736574975 rfl
  have hInt84 : (1037067822811902307191119978404701 : Int) * 1099511627776 ≤ (3314752577076 : Int) * 343997961675896236624125624320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41082974991989781620655887745024 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F02AtanValue.hi))) = N3.frac (3314752577076) 1099511627776 := root129_rup_cert (3314752577076 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082F02.g.lo = N3.frac (3314752576965) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3314752576965 : Int) * 1099511627776 = (3314752576965 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F02AtanValue.lo))) = q11EdgeS001G004082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082F02.g.hi = N3.frac (828688144269) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3314752577076 : Int) * 274877906944 = (828688144269 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F02AtanValue.hi))) = q11EdgeS001G004082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082F02.l.lo = N3.frac (3496579662389) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496579662389 : Int) * 2199023255552 = (3496579662389 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.lo) = q11EdgeS001G004082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082F02.l.hi = N3.frac (1748289831217) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1748289831217 : Int) * 1099511627776 = (1748289831217 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F02LogValue.hi) = q11EdgeS001G004082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082F02.a.lo = N3.frac (427399447583) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (427399447583 : Int) * 274877906944 = (427399447583 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G004082F02AtanValue.lo = q11EdgeS001G004082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082F02.a.hi = N3.frac (854798895167) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (854798895167 : Int) * 549755813888 = (854798895167 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G004082F02AtanValue.hi = q11EdgeS001G004082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082F02_exact : edge (q11EdgeS001G004082X + frequencyEdge 2) q11EdgeS001G004082Y = q11EdgeS001G004082F02 := by
  rw [q11EdgeS001G004082F02U_exact]
  exact q11EdgeS001G004082F02AtU_exact

end Li2Lean.P0.Q11Data
end
